#!/usr/bin/env python3
"""Run isolated, real compiler/LiteSVM boundary checks; write measured local evidence."""

import argparse
import copy
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
MAX = (1 << 64) - 1
ARITH_ERROR = 0x1800000000
TALLY = re.compile(
    r"^\s+(\w+): (\d+) accepted, (\d+) rejected as expected, "
    r"(\d+) excluded by the runtime, (\d+) mismatched; (.+)$", re.M
)


def dump(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable(value):
    found = shutil.which(str(value))
    if found:
        return found
    path = Path(value).resolve()
    if path.is_file():
        return str(path)
    raise RuntimeError(f"executable not found: {value}")


class Runner:
    def __init__(self, out, lean_path=None):
        self.out = out
        self.commands = []
        self.env = os.environ.copy()
        if lean_path:
            self.env["LEAN_PATH"] = lean_path

    def run(self, name, args, code=0, contains=()):
        started = time.perf_counter()
        p = subprocess.run(list(map(str, args)), cwd=ROOT, text=True,
                           encoding="utf-8", errors="replace", capture_output=True, env=self.env)
        elapsed = time.perf_counter() - started
        output = p.stdout + p.stderr
        log = self.out / "logs" / f"{name}.log"
        log.write_text(output, encoding="utf-8")
        record = {"name": name, "args": list(map(str, args)), "exitCode": p.returncode,
                  "elapsedSeconds": round(elapsed, 6), "log": str(log.relative_to(self.out))}
        self.commands.append(record)
        if p.returncode != code or any(s not in output for s in contains):
            record["expectedExitCode"] = code
            raise RuntimeError(f"{name}: unexpected outcome; see {log}\n{output[-2500:]}")
        print(f"{name}: expected exit {p.returncode}, {elapsed:.3f}s", flush=True)
        return output


def tally(text):
    rows = {m[0]: {"accepted": int(m[1]), "rejected": int(m[2]),
                   "excluded": int(m[3]), "mismatched": int(m[4]), "cu": m[5]}
            for m in TALLY.findall(text)}
    if not rows:
        raise RuntimeError("harness emitted no recognized replay tally")
    return rows


def assert_tally(observed, expected):
    if observed.keys() != expected.keys():
        raise RuntimeError(f"unexpected instruction names: {observed}")
    for instruction, counts in expected.items():
        got = observed[instruction]
        if any(got[k] != v for k, v in counts.items()):
            raise RuntimeError(f"replay count disagreement for {instruction}: {got}; wanted {counts}")


def independent_arithmetic(doc):
    """Third check: Python's unbounded integers, not compiler arithmetic helpers."""
    counts = {}
    for case in doc["cases"]:
        op = case["instruction"]
        row = counts.setdefault(op, dict(accepted=0, rejected=0, excluded=0, mismatched=0))
        a = int.from_bytes(bytes.fromhex(case["accounts"][0]["data"])[8:16], "little")
        b = int.from_bytes(bytes.fromhex(case["data"])[8:16], "little")
        if op == "add":
            result = a + b
        elif op == "sub":
            result = a - b
        elif op == "mul":
            result = a * b
        elif op == "div":
            result = None if b == 0 else a // b
        else:
            result = None if b == 0 else a % b
        valid = result is not None and 0 <= result <= MAX
        expected_code = 0 if valid else ARITH_ERROR
        if int(case["code"]) != expected_code:
            raise RuntimeError(f"Python/source arithmetic disagreement: {case['defect']}")
        if valid:
            got = int.from_bytes(bytes.fromhex(case["post"][0]["data"])[8:16], "little")
            if got != result:
                raise RuntimeError(f"Python/source post-state disagreement: {case['defect']}")
        row["accepted" if valid else "rejected"] += 1
    if len(doc["cases"]) != 405:
        raise RuntimeError("expected all 405 fixed/seeded arithmetic cases")
    return counts


VERIFY_SOURCE = """program boundary_verify {
  state Cell { value: u64, }
  permissionless instruction add(x: u64)
    accounts { mut cell: Cell }
    ensures exact: cell.value == old(cell.value) + x
  { cell.value += x; }
}
"""


def verification_checks(r, crust, harness, out, seed):
    folder = out / "verification"
    folder.mkdir(exist_ok=True)
    src = folder / "original.crust"
    src.write_text(VERIFY_SOURCE, encoding="utf-8")
    r.run("verify-build", [crust, "build", src, "--out", folder])
    elf = folder / "boundary_verify.so"
    receipt_path = folder / "boundary_verify.receipt.json"
    r.run("verify-original", [crust, "verify", src, elf], contains=("verification succeeded",))
    r.run("verify-vectors", [crust, "test", src, "--out", folder, "--seed", seed, "--cases", 64])
    vectors = folder / "boundary_verify.vectors.json"
    original_replay = tally(r.run("verify-original-replay", [harness, "replay", elf, vectors]))
    raw = elf.read_bytes()
    variants = {
        "header-two-bytes": bytes([raw[0] ^ 1, raw[1] ^ 1]) + raw[2:],
        "middle-two-bytes": raw[:len(raw)//2] + bytes(
            [raw[len(raw)//2] ^ 0x55, raw[len(raw)//2+1] ^ 0xAA]) + raw[len(raw)//2+2:],
        "tail-two-bytes": raw[:-2] + bytes([raw[-2] ^ 1, raw[-1] ^ 2]),
        "separated-three-bytes": bytes(b ^ (1 if i in (4, len(raw)//2, len(raw)-8) else 0)
                                       for i, b in enumerate(raw)),
        "truncate-two-bytes": raw[:-2],
        "append-two-bytes": raw + b"\x00\x00",
    }
    mutations = []
    for name, content in variants.items():
        path = folder / f"{name}.so"
        path.write_bytes(content)
        r.run(f"elf-{name}", [crust, "verify", src, path], code=1,
              contains=("FAILED", "is the image this compiler produces", "verification failed"))
        r.run(f"binding-{name}", [harness, "replay", path, vectors], code=1,
              contains=("these vectors were written for a different ELF",))
        mutations.append({"name": name, "bytes": len(content), "sha256": digest(path),
                          "verification": "correct rejection", "replay": "ELF binding rejection"})

    spec_results = []
    for name, clause, exit_code in [
        ("false-spec", "cell.value == old(cell.value) + x + 1", 1),
        ("weaker-true-spec", "cell.value >= old(cell.value)", 0),
    ]:
        path = folder / f"{name}.crust"
        path.write_text(VERIFY_SOURCE.replace("cell.value == old(cell.value) + x", clause), encoding="utf-8")
        r.run(name, [crust, "verify", path, elf], code=exit_code,
              contains=(("NOT verified", "ok  ", "verification failed") if exit_code else
                        ("verified: 1/1", "verification succeeded")))
        spec_results.append({"name": name, "sourceSha256": digest(path), "expectedExitCode": exit_code,
                             "sameExecutableBody": True})

    original_receipt = receipt_path.read_bytes()
    receipt = json.loads(original_receipt)
    variants = {}
    changed = copy.deepcopy(receipt)
    changed["source"]["sha256"] = "0" * 64
    variants["receipt-source-sha"] = changed
    changed = copy.deepcopy(receipt)
    changed["elf"]["sha256"] = "0" * 64
    variants["receipt-elf-sha"] = changed
    changed = copy.deepcopy(receipt)
    changed["checks"] = {key: False for key in changed["checks"]}
    changed["obligations"] = ["fabricated.obligation"]
    variants["receipt-claims"] = changed
    try:
        for name, changed in variants.items():
            dump(receipt_path, changed)
            r.run(name, [crust, "verify", src, elf], contains=("verification succeeded",))
    finally:
        receipt_path.write_bytes(original_receipt)
    return {"originalElfSha256": digest(elf), "originalReplay": original_replay,
            "multiByteElfChanges": mutations,
            "specChanges": spec_results,
            "receiptChanges": {name: "accepted: verify does not consume the receipt" for name in variants}}


def main():
    suffix = ".exe" if os.name == "nt" else ""
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, default=20261226)
    p.add_argument("--out", type=Path, default=ROOT / "build" / "round2-boundary")
    p.add_argument("--lake", default=os.environ.get("CRUST_BOUNDARY_LAKE", "lake"))
    p.add_argument("--lean", help="optional direct Lean executable; avoids invoking lake env")
    p.add_argument("--lean-path", help="optional process-only LEAN_PATH for an existing read-only build")
    p.add_argument("--rent-probe", type=Path, help="optional prebuilt runtime probe executable")
    p.add_argument("--rustc", default="rustc", help="Rust compiler used only if the rent probe is not prebuilt")
    p.add_argument("--crust", default=ROOT / ".lake/build/bin" / f"crust-svm{suffix}")
    p.add_argument("--harness", default=ROOT / "harness/target/debug" / f"crust-svm-harness{suffix}")
    args = p.parse_args()
    if not 0 <= args.seed <= MAX:
        p.error("--seed must fit in u64")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "logs").mkdir(exist_ok=True)
    r = Runner(out, args.lean_path)
    report = {"schema": "crust-svm/round2-boundary/v1", "seed": args.seed,
              "startedAtUtc": datetime.now(timezone.utc).isoformat(),
              "scope": "local functional compiler/source-semantics/LiteSVM testing",
              "unexpectedOutcomes": [], "commands": r.commands}
    try:
        lake, crust, harness = map(executable, (args.lake, args.crust, args.harness))
        report["tools"] = {"lake": lake, "compiler": crust, "harness": harness,
                           "python": sys.version, "platform": sys.platform,
                           "leanPath": args.lean_path, "compilerSha256": digest(Path(crust)),
                           "harnessSha256": digest(Path(harness))}
        report["revision"] = r.run("revision", ["git", "rev-parse", "HEAD"]).strip()
        report["fixtureSha256"] = {name: digest(HERE / name) for name in
                                  ("arithmetic.crust", "rent.crust", "Boundary.lean", "run.py", "probe.rs")}
        r.run("lake-version", [lake, "--version"])
        r.run("compiler-version", [crust, "--version"])
        r.run("arithmetic-build", [crust, "build", HERE / "arithmetic.crust", "--out", out])
        r.run("rent-build", [crust, "build", HERE / "rent.crust", "--out", out])
        probe_path = args.rent_probe.resolve() if args.rent_probe else out / f"rent-probe{suffix}"
        if args.rent_probe is None:
            deps = ROOT / "harness/target/debug/deps"
            libraries = {}
            for crate in ("litesvm", "solana_rent"):
                candidates = list(deps.glob(f"lib{crate}-*.rlib"))
                if len(candidates) != 1:
                    raise RuntimeError(f"expected one locked {crate} rlib in {deps}; found {len(candidates)}")
                libraries[crate] = candidates[0]
            rustc = executable(args.rustc)
            r.run("rent-probe-build", [rustc, "--edition", "2021", HERE / "probe.rs", "-o", probe_path,
                "--extern", f"litesvm={libraries['litesvm']}",
                "--extern", f"solana_rent={libraries['solana_rent']}", "-L", f"dependency={deps}"])
        runtime_rent = json.loads(r.run("runtime-rent-probe", [executable(probe_path)]))
        if runtime_rent.get("schema") != "crust-svm/runtime-rent-probe/v1":
            raise RuntimeError("unrecognized runtime rent probe output")
        if not (1 < runtime_rent["minimum0"] <= 890880 and
                runtime_rent["minimum0"] <= runtime_rent["minimum16"] <= 1002240):
            raise RuntimeError("runtime minima outside the supported legacy-control fixture range")
        report["runtimeRent"] = runtime_rent
        report["runtimeRent"]["probeSha256"] = digest(probe_path)
        report["legacyRentAssumption"] = {"lamportsPerByte": 6960, "minimum0": 890880,
            "minimum16": 1002240,
            "finding": "The initial 6960 assumption was not the active LiteSVM rent configuration. "
                       "The current runtime sysvar is read independently and both boundaries are replayed."}
        lean_command = [executable(args.lean)] if args.lean else [lake, "env", "lean"]
        r.run("source-fixtures", [*lean_command, "--run", HERE / "Boundary.lean", out, args.seed,
              runtime_rent["minimum16"], runtime_rent["minimum0"]],
              contains=("checker: original accepted; 6 multi-byte/truncation/extension changes rejected",))
        report["artifactChecker"] = {"original": "accepted", "changedArtifactsRejected": 6}
        arith = out / "arithmetic.vectors.json"
        doc = json.loads(arith.read_text(encoding="utf-8"))
        expected = independent_arithmetic(doc)
        if doc["elfSha256"] != digest(out / "boundary_arithmetic.so"):
            raise RuntimeError("arithmetic vector/compiler ELF binding differs")
        observed = tally(r.run("arithmetic-replay", [harness, "replay", out / "boundary_arithmetic.so", arith]))
        assert_tally(observed, expected)
        report["arithmetic"] = {"cases": len(doc["cases"]), "observed": observed,
                                "vectorsSha256": digest(arith), "elfSha256": doc["elfSha256"]}
        rent_results = []
        for vector in sorted(out.glob("rent-*.vectors.json")):
            name = vector.name.removeprefix("rent-").removesuffix(".vectors.json")
            category = "excluded" if name in ("source-below", "dest-below") else (
                "rejected" if name in ("source-underflow", "dest-overflow") else "accepted")
            if name == "legacy-source-below" and 1002239 < runtime_rent["minimum16"]:
                category = "excluded"
            if name == "legacy-dest-below" and 890879 < runtime_rent["minimum0"]:
                category = "excluded"
            counts = dict(accepted=0, rejected=0, excluded=0, mismatched=0)
            counts[category] = 1
            observed = tally(r.run(f"rent-{name}", [harness, "replay", out / "boundary_rent.so", vector]))
            assert_tally(observed, {"transfer": counts})
            if category == "excluded":
                # The public harness hides runtime reasons for code=0. Deliberately expect an
                # error here to make it print the real runtime reason. This diagnostic MUST
                # mismatch and MUST exit 1; it is never counted as a successful replay.
                diagnostic = json.loads(vector.read_text(encoding="utf-8"))
                diagnostic["cases"][0]["code"] = "1"
                probe = out / f"diagnostic-{name}.json"
                dump(probe, diagnostic)
                r.run(f"rent-reason-{name}", [harness, "replay", out / "boundary_rent.so", probe], code=1,
                      contains=("MISMATCH case 0", "transaction error InsufficientFundsForRent"))
            rent_results.append({"case": name, "classification": category, "observed": observed,
                                 "vectorsSha256": digest(vector)})
        if len(rent_results) != 12:
            raise RuntimeError("expected all 10 runtime-boundary and 2 legacy-control rent fixtures")
        report["rent"] = rent_results
        sampled = out / "sampled"
        r.run("seeded-source-test", [crust, "test", HERE / "arithmetic.crust", "--out", sampled,
                                     "--seed", args.seed, "--cases", 256])
        report["sampledReplay"] = tally(r.run("seeded-source-replay", [harness, "replay",
            out / "boundary_arithmetic.so", sampled / "boundary_arithmetic.vectors.json"]))
        report["verification"] = verification_checks(r, crust, harness, out, args.seed)
        report["status"] = "passed"
    except Exception as exc:
        report["status"] = "failed"
        report["unexpectedOutcomes"].append(str(exc))
        print(str(exc), file=sys.stderr)
    finally:
        dump(out / "report.json", report)
    print(f"Evidence: {out / 'report.json'}")
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
