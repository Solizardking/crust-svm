#!/usr/bin/env python3
"""Adversarial fuzzing and mutation suite for crust-svm (slot crust-svm-4, part A).

Rerun with one command:
    python3 scripts/adversarial.py

It needs the binaries produced by `scripts/check.sh` (or any earlier
`lake build` plus `cargo build --locked` in harness/): crust-svm and
crust-svm-harness, and the compiled example ELFs in build/.

The suite:
  1. generates deterministic fuzz seeds with `crust-svm test` (the Lean
     generator now samples 2^32 edges and exact rent-exempt boundaries),
     replays every kept vector in LiteSVM, and checks counts and rent
     exclusions;
  2. records which u64 edges and rent-boundary accounts were actually
     covered by the kept vectors;
  3. mutates the ELF bytes in several multi-byte ways and requires each
     mutation to be rejected (harness always; verifier for a sample);
  4. mutates the source specification, the vector file and the receipt,
     and reports what is rejected or not caught.

Only the Python standard library is used. Everything is local; no
network, wallet, key or deployment is involved.
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CRUST = ROOT / ".lake" / "build" / "bin" / "crust-svm"
HARNESS = ROOT / "harness" / "target" / "debug" / "crust-svm-harness"
EXAMPLES = ("counter", "ledger", "pool", "vault")
RENT_PER_BYTE = 5080  # LiteSVM 0.18.2 active SIMD-0437 rate
ACCOUNT_OVERHEAD = 128
U64_EDGES = (
    0,
    1,
    0xFFFFFFFF,
    0x100000000,
    0x100000001,
    0x7FFFFFFFFFFFFFFF,
    0x8000000000000000,
    0xFFFFFFFFFFFFFFFE,
    0xFFFFFFFFFFFFFFFF,
)
TALLY_RE = re.compile(
    r"^\s{2}(\w+): (\d+) accepted, (\d+) rejected as expected, "
    r"(\d+) excluded by the runtime, (\d+) mismatched;")
EXCLUDED_RE = re.compile(r"^\s{4}excluded \((\d+)\): (.+)$")


def run(argv, cwd=ROOT, timeout=900, check=False):
    result = subprocess.run(
        [str(a) for a in argv], cwd=cwd, capture_output=True, text=True,
        timeout=timeout)
    if check and result.returncode != 0:
        raise SystemExit(
            f"command failed ({result.returncode}): {' '.join(map(str, argv))}\n"
            f"{result.stdout}\n{result.stderr}")
    return result


def sha256_file(path: Path) -> str:
    import hashlib
    return hashlib.sha256(path.read_bytes()).hexdigest()


def ensure_example(name: str) -> tuple[Path, Path]:
    """Return (source, ELF); build the ELF into build/ when it is missing."""
    source = ROOT / "examples" / f"{name}.crust"
    elf = ROOT / "build" / f"{name}.so"
    if not elf.is_file():
        run([CRUST, "build", source, "-o", ROOT / "build"], timeout=600, check=True)
    return source, elf


def parse_replay(stdout: str):
    tallies = []
    current = None
    for line in stdout.splitlines():
        match = TALLY_RE.match(line)
        if match:
            current = {
                "instruction": match.group(1),
                "accepted": int(match.group(2)),
                "rejected": int(match.group(3)),
                "excluded": int(match.group(4)),
                "mismatched": int(match.group(5)),
                "excluded_reasons": {},
            }
            tallies.append(current)
            continue
        match = EXCLUDED_RE.match(line)
        if match and current is not None:
            current["excluded_reasons"][match.group(2)] = int(match.group(1))
    return tallies


def inspect_vectors(doc: dict, counters: dict):
    """Update edge/rent coverage counters from one vector document."""
    for case in doc.get("cases", []):
        for account in case.get("accounts", []):
            raw = bytes.fromhex(account["data"])
            for offset in range(0, len(raw) - 7, 8):
                value = int.from_bytes(raw[offset:offset + 8], "little")
                if value in U64_EDGES:
                    counters["u64_edges_seen"][str(value)] += 1
            lamports = int(account["lamports"])
            minimum = (ACCOUNT_OVERHEAD + len(raw)) * RENT_PER_BYTE
            if lamports < minimum:
                counters["rent_below"] += 1
            elif lamports == minimum:
                counters["rent_equal"] += 1
            else:
                counters["rent_above"] += 1
            if minimum > 0 and lamports == minimum - 1:
                counters["rent_minus_1"] += 1
            if lamports == minimum:
                counters["rent_exact"] += 1
            if lamports == minimum + 1:
                counters["rent_plus_1"] += 1
            if lamports == 1:
                counters["rent_one_lamport"] += 1
        raw = bytes.fromhex(case["data"])
        for offset in range(0, len(raw) - 7, 8):
            value = int.from_bytes(raw[offset:offset + 8], "little")
            if value in U64_EDGES:
                counters["u64_edges_seen"][str(value)] += 1
        for post in case.get("post", []):
            raw = bytes.fromhex(post["data"])
            for offset in range(0, len(raw) - 7, 8):
                value = int.from_bytes(raw[offset:offset + 8], "little")
                if value in U64_EDGES:
                    counters["u64_edges_seen"][str(value)] += 1


def fuzz_suite(work_dir: Path, seeds: list[int], cases: int, report: dict):
    counters = {
        "u64_edges_seen": {str(edge): 0 for edge in U64_EDGES},
        "rent_below": 0,
        "rent_equal": 0,
        "rent_above": 0,
        "rent_minus_1": 0,
        "rent_exact": 0,
        "rent_plus_1": 0,
        "rent_one_lamport": 0,
    }
    seed_rows = []
    for name in EXAMPLES:
        _, elf = ensure_example(name)
        for seed in seeds:
            out_dir = work_dir / f"seed-{seed}"
            result = run(
                [CRUST, "test", ROOT / "examples" / f"{name}.crust",
                 "--seed", str(seed), "--cases", str(cases), "-o", out_dir],
                timeout=900)
            if result.returncode != 0:
                raise SystemExit(
                    f"crust-svm test failed for {name} seed {seed}:\n"
                    f"{result.stdout}\n{result.stderr}")
            vector_path = out_dir / f"{name}.vectors.json"
            if not vector_path.is_file():
                raise SystemExit(f"missing vector file {vector_path}")
            doc = json.loads(vector_path.read_text(encoding="utf-8"))
            if doc.get("elfSha256") != sha256_file(elf):
                raise SystemExit(f"{vector_path}: ELF digest mismatch")
            inspect_vectors(doc, counters)
            replay = run([HARNESS, "replay", elf, vector_path], timeout=900)
            tallies = parse_replay(replay.stdout)
            total = sum(t["accepted"] + t["rejected"] + t["excluded"]
                        + t["mismatched"] for t in tallies)
            mismatched = sum(t["mismatched"] for t in tallies)
            excluded = sum(t["excluded"] for t in tallies)
            excluded_reasons = {}
            for t in tallies:
                for reason, count in t["excluded_reasons"].items():
                    excluded_reasons[reason] = excluded_reasons.get(reason, 0) + count
            row = {
                "example": name,
                "seed": seed,
                "cases_requested": cases,
                "vectors": len(doc.get("cases", [])),
                "replayed": total,
                "accepted": sum(t["accepted"] for t in tallies),
                "rejected": sum(t["rejected"] for t in tallies),
                "excluded": excluded,
                "excluded_reasons": excluded_reasons,
                "mismatched": mismatched,
                "replay_exit": replay.returncode,
                "replay_stdout": replay.stdout.strip(),
                "replay_stderr": replay.stderr.strip(),
            }
            seed_rows.append(row)
            if replay.returncode != 0 or mismatched != 0 or total != len(doc.get("cases", [])):
                raise SystemExit(
                    f"replay failed for {name} seed {seed} (exit {replay.returncode}):\n"
                    f"{replay.stdout}\n{replay.stderr}")
            unexpected = [reason for reason in excluded_reasons
                          if "InsufficientFundsForRent" not in reason]
            if unexpected:
                raise SystemExit(f"{name} seed {seed}: unexpected exclusions {unexpected}")
            print(f"ok  fuzz {name} seed={seed}: {total} vectors, "
                  f"{row['accepted']} accepted, {row['rejected']} rejected, "
                  f"{excluded} excluded by rent, 0 mismatched")
    missing_edges = [edge for edge, count in counters["u64_edges_seen"].items()
                     if count == 0]
    if missing_edges:
        print(f"NOTE: u64 edge values not seen in kept vectors: {missing_edges}")
    report["fuzz"] = {"seeds": seeds, "cases": cases, "runs": seed_rows,
                      "coverage": counters,
                      "u64_edges_missing": missing_edges}
    print("fuzz coverage: "
          + ", ".join(f"{edge}={count}" for edge, count in
                      counters["u64_edges_seen"].items() if str(edge) in
                      [str(e) for e in U64_EDGES]))
    print(f"rent boundary accounts: below={counters['rent_below']} "
          f"equal={counters['rent_equal']} above={counters['rent_above']} "
          f"(min-1={counters['rent_minus_1']}, exact={counters['rent_exact']}, "
          f"min+1={counters['rent_plus_1']}, one-lamport={counters['rent_one_lamport']})")
    return counters


def mutate_elf(data: bytes) -> dict[str, bytes]:
    mid = (len(data) // 16) * 8
    mutations = {}
    mutations["magic_zero"] = b"\x00\x00\x00\x00" + data[4:]
    # ELF64 header fields e_type/e_machine/e_version at offset 16 (bytes 8..15 are zero padding).
    mutations["header_fields_zero"] = data[:16] + b"\x00" * 8 + data[24:]
    swapped = bytearray(data)
    first = mid
    second = min(mid + 8, len(data) - 8)
    if data[first:first + 8] == data[second:second + 8]:
        second = max(0, first - 8)
    swapped[first:first + 8], swapped[second:second + 8] = (
        swapped[second:second + 8], swapped[first:first + 8])
    mutations["code_word_swap"] = bytes(swapped)
    inverted = bytearray(data)
    inverted[mid:mid + 32] = bytes(byte ^ 0xFF for byte in data[mid:mid + 32])
    mutations["code_window_invert_32"] = bytes(inverted)
    overwritten = bytearray(data)
    overwritten[mid:mid + 16] = bytes(byte ^ 0xAA for byte in data[mid:mid + 16])
    mutations["code_window_aa_16"] = bytes(overwritten)
    flipped = bytearray(data)
    flipped[len(data) // 3] ^= 0x01
    flipped[(2 * len(data)) // 3] ^= 0x80
    mutations["two_bit_flips"] = bytes(flipped)
    mutations["truncate_8"] = data[:-8]
    mutations["append_8"] = data + b"\x00" * 8
    for label, mutated in list(mutations.items()):
        if mutated == data:
            raise SystemExit(f"internal error: mutation {label} did not change the ELF")
    return mutations


def elf_mutation_suite(work_dir: Path, report: dict, verify_all: bool):
    mutations_dir = work_dir / "elf-mutations"
    mutations_dir.mkdir(parents=True, exist_ok=True)
    rows = []
    verify_sample = {"counter": {"magic_zero", "code_word_swap", "truncate_8"},
                     "pool": {"code_word_swap"}}
    for name in EXAMPLES:
        _, elf = ensure_example(name)
        vector_path = work_dir / "seed-2" / f"{name}.vectors.json"
        if not vector_path.is_file():
            # Fall back to the checked-in generated vector if a custom seed list was used.
            vector_path = ROOT / "build" / f"{name}.vectors.json"
        original = elf.read_bytes()
        for label, mutated in mutate_elf(original).items():
            target = mutations_dir / f"{name}-{label}.so"
            target.write_bytes(mutated)
            replay = run([HARNESS, "replay", target, vector_path], timeout=300)
            rejected_by_harness = replay.returncode != 0
            verified = None
            if verify_all or label in verify_sample.get(name, set()):
                verify = run([CRUST, "verify", ROOT / "examples" / f"{name}.crust",
                              target], timeout=300)
                verified = verify.returncode != 0
            caught = rejected_by_harness and (verified is not False)
            rows.append({
                "example": name,
                "mutation": label,
                "bytes": len(mutated),
                "harness_exit": replay.returncode,
                "harness_rejected": rejected_by_harness,
                "verifier_checked": verified is not None,
                "verifier_rejected": verified,
                "caught": caught,
            })
            if not caught:
                raise SystemExit(
                    f"ELF mutation NOT rejected: {name}/{label} "
                    f"(harness exit {replay.returncode}, verifier {verified})")
            detail = "harness" + ("" if verified is None else
                                  (", verifier" if verified else ", VERIFIER MISSED"))
            print(f"ok  ELF mutation {name}/{label}: rejected by {detail}")
    report["elf_mutations"] = rows
    return rows


def vector_mutation_suite(work_dir: Path, report: dict):
    vector_path = work_dir / "seed-2" / "counter.vectors.json"
    if not vector_path.is_file():
        vector_path = ROOT / "build" / "counter.vectors.json"
    doc = json.loads(vector_path.read_text(encoding="utf-8"))
    elf = ROOT / "build" / "counter.so"
    rows = []

    def expect_rejected(label: str, mutated_doc: dict):
        target = work_dir / f"vector-{label}.json"
        target.write_text(json.dumps(mutated_doc), encoding="utf-8")
        replay = run([HARNESS, "replay", elf, target], timeout=300)
        rejected = replay.returncode != 0
        rows.append({"mutation": label, "harness_exit": replay.returncode,
                     "rejected": rejected})
        if not rejected:
            raise SystemExit(f"vector mutation NOT rejected: {label}")
        print(f"ok  vector mutation {label}: rejected by harness "
              f"({replay.stderr.strip().splitlines()[0] if replay.stderr.strip() else 'mismatch'})")

    bad_hash = copy.deepcopy(doc)
    bad_hash["elfSha256"] = ("0" if bad_hash["elfSha256"][0] != "0" else "1") + bad_hash["elfSha256"][1:]
    expect_rejected("elfSha256", bad_hash)

    bad_code = copy.deepcopy(doc)
    accepted = next(case for case in bad_code["cases"] if case["code"] == "0")
    accepted["code"] = "1"
    expect_rejected("expected_code", bad_code)

    bad_post = copy.deepcopy(doc)
    accepted = next(case for case in bad_post["cases"] if case["code"] == "0")
    accepted["post"][0]["lamports"] = str(int(accepted["post"][0]["lamports"]) + 1)
    expect_rejected("expected_post_lamports", bad_post)

    bad_data = copy.deepcopy(doc)
    accepted = next(case for case in bad_data["cases"] if case["code"] == "0")
    raw = bytearray.fromhex(accepted["data"])
    raw[-1] ^= 0x01
    accepted["data"] = raw.hex()
    expect_rejected("case_data", bad_data)
    report["vector_mutations"] = rows
    return rows


def spec_and_receipt_suite(work_dir: Path, report: dict):
    rows = []
    source = ROOT / "examples" / "counter.crust"
    text = source.read_text(encoding="utf-8")
    mutated = text.replace(
        "counter.count == old(counter.count) + by",
        "counter.count == old(counter.count) + by + 1")
    if mutated == text:
        raise SystemExit("counter.crust clause not found for spec mutation")
    bad_source = work_dir / "counter-spec-mutated.crust"
    bad_source.write_text(mutated, encoding="utf-8")
    result = run([CRUST, "verify", bad_source, ROOT / "build" / "counter.so"], timeout=300)
    spec_rejected = result.returncode != 0
    rows.append({"mutation": "ensures_clause_strengthened", "verify_exit": result.returncode,
                 "rejected": spec_rejected, "caught": spec_rejected})
    if not spec_rejected:
        raise SystemExit("source specification mutation was NOT rejected by verify")
    print("ok  spec mutation (ensures + 1): rejected by crust-svm verify")

    receipt = ROOT / "build" / "counter.receipt.json"
    if not receipt.is_file():
        run([CRUST, "build", source, "-o", ROOT / "build"], timeout=600, check=True)
    original_receipt = receipt.read_text(encoding="utf-8")
    try:
        doc = json.loads(original_receipt)
        doc["elf"]["sha256"] = "0" * 64
        doc["checks"]["elf-image"] = False
        doc["obligations"] = ["tampered.clause"]
        receipt.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
        verified = run([CRUST, "verify", source, ROOT / "build" / "counter.so"], timeout=300)
        replayed = run([HARNESS, "replay", ROOT / "build" / "counter.so",
                        ROOT / "build" / "counter.vectors.json"], timeout=300)
    finally:
        receipt.write_text(original_receipt, encoding="utf-8")
    caught = verified.returncode != 0 or replayed.returncode != 0
    rows.append({
        "mutation": "receipt_elf_sha256_checks_obligations",
        "verify_exit": verified.returncode,
        "harness_exit": replayed.returncode,
        "caught": caught,
    })
    if caught:
        print("ok  receipt mutation rejected")
    else:
        print("REPORTED UNCAUGHT: receipt JSON mutation is not rejected by verify or harness "
              "(the receipt is advisory; neither tool reads it)")
    report["spec_and_receipt_mutations"] = rows
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seeds", default="2,3",
                        help="comma-separated seeds for crust-svm test (default: 2,3)")
    parser.add_argument("--cases", type=int, default=2000,
                        help="inputs per instruction per seed (default: 2000)")
    parser.add_argument("--work-dir", type=Path, default=ROOT / "build" / "adversarial")
    parser.add_argument("--verify-all-elfs", action="store_true",
                        help="run crust-svm verify on every ELF mutation (slower)")
    parser.add_argument("--report", type=Path, default=None,
                        help="write JSON report here (default: <work-dir>/report.json)")
    args = parser.parse_args()
    if not CRUST.is_file() or not HARNESS.is_file():
        raise SystemExit(
            f"missing binaries: {CRUST} and {HARNESS}\n"
            "run `scripts/check.sh` first (or `lake build crust-svm tests` and "
            "`cargo build --locked` in harness/)")
    work_dir = args.work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)
    seeds = [int(seed) for seed in args.seeds.split(",") if seed.strip()]
    if not seeds:
        raise SystemExit("at least one seed is required")
    report = {"schema": "crust-svm/adversarial-report/v1",
              "seeds": seeds, "cases": args.cases}
    fuzz_suite(work_dir, seeds, args.cases, report)
    elf_mutation_suite(work_dir, report, args.verify_all_elfs)
    vector_mutation_suite(work_dir, report)
    spec_and_receipt_suite(work_dir, report)
    report_path = args.report or (work_dir / "report.json")
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    uncaught = [row for row in report["spec_and_receipt_mutations"] if not row["caught"]]
    print(f"adversarial suite passed; report: {report_path}")
    if uncaught:
        print(f"uncaught mutations reported: {[row['mutation'] for row in uncaught]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
