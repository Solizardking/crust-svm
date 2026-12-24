#!/usr/bin/env python3
"""Reproducible size and LiteSVM compute-unit benchmark for crust-svm.

Rerun with one command (from the crust-svm repository root):

    python3 scripts/benchmark.py --crust /path/to/Solizardking/Crust \
        --crust-python /path/to/python-with-solders-0.29.0

The Crust checkout must be at the pinned commit below. The Crust Python
interpreter needs solders==0.29.0 (and the Crust checkout's own Python
requirements) because the Crust side of the comparison is measured with
Crust's own replay scripts. `crust-svm` is measured with its own harness,
which uses LiteSVM 0.18.2 from harness/Cargo.lock.

The comparison uses the closest built-in Crust sBPF targets, which are
fixed-shape local fixtures rather than identical programs: counter <->
sbpf-counter, ledger <-> sbpf-token (CTC1 transfer), vault <->
sbpf-payment (guarded payment vault with a CTC1 token child), pool <->
sbpf-draft-amm (constant-product swap kernels). Sizes are exact ELF byte
counts. Compute units are measured only on accepted synthetic cases and
are not a claim about another compiler or about general performance.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRUST = ROOT / ".lake" / "build" / "bin" / "crust-svm"
HARNESS = ROOT / "harness" / "target" / "debug" / "crust-svm-harness"
PINNED_CRUST = "53ea682ffc6f3803bda7235a50e9011fa25c064b"
EXAMPLES = ("counter", "ledger", "pool", "vault")
REPLAY_CU_RE = re.compile(
    r"^\s{2}(\w+): (\d+) accepted, (\d+) rejected as expected, "
    r"(\d+) excluded by the runtime, (\d+) mismatched; "
    r"(?:(\d+)\.\.(\d+) CU, median (\d+)|no successful case)")
SHA_RE = re.compile(r"sha256 ([0-9a-f]{64})")


def run(argv, cwd=ROOT, env=None, timeout=900, check=True):
    result = subprocess.run(
        [str(a) for a in argv], cwd=cwd, env=env, capture_output=True, text=True,
        timeout=timeout)
    if check and result.returncode != 0:
        raise SystemExit(
            f"command failed ({result.returncode}): {' '.join(map(str, argv))}\n"
            f"{result.stdout}\n{result.stderr}")
    return result


def git_head(repo: Path) -> str | None:
    try:
        out = subprocess.run(
            ["git", "-C", str(repo), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True)
        return out.stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def stats_of(values: list[int]) -> dict:
    values = sorted(values)
    return {
        "count": len(values),
        "min": values[0],
        "median": statistics.median(values),
        "max": values[-1],
    }


def crust_svm_side(work: Path) -> dict:
    if not CRUST.is_file() or not HARNESS.is_file():
        raise SystemExit(
            f"missing binaries {CRUST} / {HARNESS}; run scripts/check.sh first")
    rows = {}
    for name in EXAMPLES:
        source = ROOT / "examples" / f"{name}.crust"
        elf = ROOT / "build" / f"{name}.so"
        vectors = ROOT / "build" / f"{name}.vectors.json"
        if not elf.is_file():
            run([CRUST, "build", source, "-o", ROOT / "build"], timeout=600)
        if not vectors.is_file():
            out_dir = work / "vectors"
            run([CRUST, "test", source, "--seed", "1", "--cases", "2000",
                 "-o", out_dir], timeout=900)
            vectors = out_dir / f"{name}.vectors.json"
        replay = run([HARNESS, "replay", elf, vectors], timeout=900)
        instructions = []
        for line in replay.stdout.splitlines():
            match = REPLAY_CU_RE.match(line)
            if match:
                row = {
                    "instruction": match.group(1),
                    "accepted": int(match.group(2)),
                    "rejected": int(match.group(3)),
                    "excluded": int(match.group(4)),
                    "mismatched": int(match.group(5)),
                }
                if match.group(6) is not None:
                    row.update({"cu_min": int(match.group(6)),
                                "cu_max": int(match.group(7)),
                                "cu_median": int(match.group(8))})
                instructions.append(row)
        if not instructions or any(row["mismatched"] for row in instructions):
            raise SystemExit(f"crust-svm replay failed for {name}:\n{replay.stdout}\n{replay.stderr}")
        data = elf.read_bytes()
        import hashlib
        rows[name] = {
            "elf_bytes": len(data),
            "elf_sha256": hashlib.sha256(data).hexdigest(),
            "vectors": str(vectors.relative_to(ROOT)) if vectors.is_relative_to(ROOT) else str(vectors),
            "instructions": instructions,
            "runtime": "LiteSVM 0.18.2 (harness/Cargo.lock)",
            "replay_stdout": replay.stdout.strip(),
        }
    return rows


def crust_env(crust: Path) -> dict:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(crust) + (os.pathsep + env["PYTHONPATH"]
                                      if env.get("PYTHONPATH") else "")
    return env


def crust_side(crust: Path, crust_python: str, work: Path) -> dict:
    head = git_head(crust)
    if head is None:
        raise SystemExit(f"{crust} is not a git checkout")
    if head != PINNED_CRUST:
        raise SystemExit(
            f"Crust checkout HEAD is {head}, expected pinned {PINNED_CRUST}.\n"
            f"Check out the pinned commit before benchmarking.")
    for rel in ("crustcli/main.py", "native/counter_replay.py", "native/token_replay.py",
                "native/payment_replay.py", "native/draft_amm_replay.py"):
        if not (crust / rel).is_file():
            raise SystemExit(f"missing Crust file {crust / rel}")
    env = crust_env(crust)
    py = crust_python
    check = run([py, "-c", "import solders; print(solders.__version__)"],
                cwd=crust, env=env, timeout=120)
    solders_version = check.stdout.strip()
    if solders_version != "0.29.0":
        raise SystemExit(f"expected solders 0.29.0 for Crust replay scripts, got {solders_version}")
    tmp = work / "crust"
    tmp.mkdir(parents=True, exist_ok=True)
    out = {"crust_commit": head, "crust_python": py,
           "solders_version": solders_version, "targets": {}}

    def emit(target: str, source: str, out_name: str) -> Path:
        dest = tmp / out_name
        run([py, "-m", "crustcli.main", "compile", source, "--target", target,
             "--out", dest], cwd=crust, env=env, timeout=300)
        return dest

    # 1. counter <-> sbpf-counter
    counter_so = emit("sbpf-counter", "native/examples/counter.crust", "counter.so")
    counter_doc = json.loads(run(
        [py, "native/counter_replay.py", counter_so], cwd=crust, env=env,
        timeout=300).stdout)
    accepted = [row["compute_units"] for row in counter_doc["cases"]
                if row["outcome"] == "ok"]
    out["targets"]["counter"] = {
        "target": "sbpf-counter",
        "source": "native/examples/counter.crust",
        "elf_bytes": counter_doc["elf_bytes"],
        "elf_sha256": counter_doc["elf_sha256"],
        "runtime": counter_doc["runtime"],
        "accepted_cases": len(accepted),
        "accepted_cu": stats_of(accepted),
        "notes": "one writable signer account; checked u64 increment",
    }

    # 2. ledger <-> sbpf-token (classical CTC1 transfer)
    token_so = emit("sbpf-token", "stdlib/token.crust", "token.so")
    token_doc = json.loads(run(
        [py, "native/token_replay.py", token_so], cwd=crust, env=env,
        timeout=300).stdout)
    accepted = [row["cu"] for row in token_doc["cases"] if row["accepted"]]
    out["targets"]["ledger"] = {
        "target": "sbpf-token",
        "source": "stdlib/token.crust",
        "elf_bytes": token_doc["elf_bytes"],
        "elf_sha256": token_doc["elf_sha256"],
        "runtime": token_doc["runtime"],
        "accepted_cases": len(accepted),
        "accepted_cu": stats_of(accepted),
        "notes": "classical CTC1 transfer fixture (checked debit/credit with nonce and epoch)",
    }

    # 3. vault <-> sbpf-payment (guarded payment vault, includes CTC1 child)
    payment_text = run([py, "native/payment_replay.py"], cwd=crust, env=env,
                       timeout=300).stdout
    payment_doc = json.JSONDecoder().raw_decode(payment_text.lstrip())[0]
    accepted = [row["cu"] for row in payment_doc["cases"] if row["accepted"]]
    out["targets"]["vault"] = {
        "target": "sbpf-payment",
        "source": "native/examples/vault.crust (+ stdlib/token.crust child)",
        "elf_bytes": payment_doc["programs"]["vault"]["bytes"],
        "elf_sha256": payment_doc["programs"]["vault"]["sha256"],
        "child_elf_bytes": payment_doc["programs"]["ctc1"]["bytes"],
        "child_elf_sha256": payment_doc["programs"]["ctc1"]["sha256"],
        "runtime": payment_doc["runtime"],
        "accepted_cases": len(accepted),
        "accepted_cu": stats_of(accepted) if accepted else None,
        "notes": "guarded token payment vault; accepted payout invokes the CTC1 child via PDA CPI",
    }

    # 4. pool <-> sbpf-draft-amm (constant-product swap kernels)
    amm_text = run([py, "native/draft_amm_replay.py"], cwd=crust, env=env,
                   timeout=300).stdout
    amm_doc = json.JSONDecoder().raw_decode(amm_text.lstrip())[0]
    out["targets"]["pool"] = {
        "target": "sbpf-draft-amm",
        "source": "examples/draft_amm.crust",
        "elf_bytes": amm_doc["elf_bytes"],
        "elf_sha256": amm_doc["elf_sha256"],
        "runtime": "LiteSVM / Solders " + amm_doc["solders_version"],
        "accepted_cases": amm_doc["swap_cu"]["count"],
        "accepted_cu": {
            "count": amm_doc["swap_cu"]["count"],
            "min": amm_doc["swap_cu"]["min"],
            "median": amm_doc["swap_cu"]["mean"],
            "max": amm_doc["swap_cu"]["max"],
            "mean": amm_doc["swap_cu"]["mean"],
        },
        "notes": "source-driven draft-AMM swap kernels; Crust script reports mean (used in median column)",
    }
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--crust", type=Path,
                        default=os.environ.get("CRUST_CHECKOUT"),
                        help="path to Solizardking/Crust checkout at the pinned commit "
                             "(or set CRUST_CHECKOUT)")
    parser.add_argument("--crust-python", default=sys.executable,
                        help="Python interpreter with solders==0.29.0 for Crust replays")
    parser.add_argument("--report", type=Path, default=ROOT / "build" / "benchmark-report.json")
    args = parser.parse_args()
    if not args.crust:
        parser.error("--crust (or CRUST_CHECKOUT) is required")
    with tempfile.TemporaryDirectory(prefix="crust-svm-bench-") as tmp:
        work = Path(tmp)
        report = {
            "schema": "crust-svm/benchmark/v1",
            "host": {"system": os.uname().sysname, "machine": os.uname().machine},
            "crust_svm_commit": git_head(ROOT),
            "crust_svm_baseline": "227bdf925efd327585ab422a1485e68c552bdb52",
            "pinned_crust_commit": PINNED_CRUST,
            "method": {
                "size": "exact ELF byte count of the built artifact",
                "cu_crust_svm": "harness/target/debug/crust-svm-harness replay on seed-1 "
                                "vectors generated by crust-svm test (accepted cases only)",
                "cu_crust": "Crust's own replay scripts in the pinned checkout using "
                            "solders 0.29.0; accepted cases only",
                "comparability": "close-equivalent local fixtures, not identical ABIs; "
                                 "the two sides use different LiteSVM versions (crust-svm "
                                 "0.18.2 vs solders 0.29.0 bundle). Not a general compiler claim.",
            },
            "crust_svm": crust_svm_side(work),
            "crust": crust_side(args.crust.resolve(), args.crust_python, work),
        }
    report["table"] = []
    for name in EXAMPLES:
        c = report["crust_svm"][name]
        t = report["crust"]["targets"][name]
        cu_values = [row for row in c["instructions"] if "cu_min" in row]
        report["table"].append({
            "example": name,
            "crust_svm_elf_bytes": c["elf_bytes"],
            "crust_target": t["target"],
            "crust_elf_bytes": t["elf_bytes"],
            "crust_child_elf_bytes": t.get("child_elf_bytes", 0),
            "crust_svm_cu_min": min(row["cu_min"] for row in cu_values),
            "crust_svm_cu_max": max(row["cu_max"] for row in cu_values),
            "crust_cu": t["accepted_cu"],
            "crust_notes": t["notes"],
        })
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("example      crust-svm size   Crust target        Crust size   crust-svm CU   Crust CU")
    for row in report["table"]:
        cc = row["crust_cu"]
        cu = f"{cc['min']}..{cc['max']} (med {cc['median']})" if cc else "-"
        extra = f" + {row['crust_child_elf_bytes']} child" if row["crust_child_elf_bytes"] else ""
        print(f"{row['example']:<12} {row['crust_svm_elf_bytes']:>10} B   "
              f"{row['crust_target']:<18} {row['crust_elf_bytes']:>6} B{extra:<10} "
              f"{row['crust_svm_cu_min']}..{row['crust_svm_cu_max']:<10} {cu}")
    print(f"report: {args.report}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
