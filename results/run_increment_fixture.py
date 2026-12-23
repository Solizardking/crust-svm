#!/usr/bin/env python3
"""Run the crust-svm synthetic increment fixture (fixtures/increment.json)
against a compiled Crust counter ELF in LiteSVM.

Modelled directly on the pinned Crust repo's native/counter_replay.py:
the compiled counter is an account-state program. The fixture input is the
account's initial 8-byte little-endian u64; the output is the account's
resulting u64 after one instruction with empty instruction data, from a
signer+writable, program-owned account. A transaction error (checked
overflow surfaces as Custom(1)) is recorded as a refusal.

Usage: run_increment_fixture.py <counter.so> <fixtures/increment.json>
Prints one JSON object: per-case outcomes plus summary counts.
Requires: solders==0.29.0 (the pinned Crust repo's native/requirements-replay.txt).
"""
import json
import struct
import sys
from pathlib import Path

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.transaction import Transaction
from solders.transaction_metadata import TransactionMetadata


def run_case(elf: bytes, value: int):
    vm, program, payer, counter = LiteSVM(), Pubkey.new_unique(), Keypair(), Keypair()
    vm.add_program(program, elf)
    if not isinstance(vm.airdrop(payer.pubkey(), 1_000_000_000), TransactionMetadata):
        raise RuntimeError("local fixture funding failed")
    data = struct.pack("<Q", value)
    balance = vm.minimum_balance_for_rent_exemption(len(data))
    vm.set_account(counter.pubkey(), Account(balance, data, program))
    tx = Transaction.new_signed_with_payer(
        [Instruction(program, b"", [AccountMeta(counter.pubkey(), True, True)])],
        payer.pubkey(), [payer, counter], vm.latest_blockhash())
    outcome = vm.send_transaction(tx)
    if isinstance(outcome, TransactionMetadata):
        after = vm.get_account(counter.pubkey())
        return {"status": "ok", "output": str(struct.unpack("<Q", bytes(after.data))[0]),
                "compute_units": outcome.compute_units_consumed()}
    err = str(outcome.err())
    after = vm.get_account(counter.pubkey())
    return {"status": "refused", "error": err,
            "account_unchanged": bytes(after.data) == data,
            "compute_units": outcome.meta().compute_units_consumed()}


def main():
    elf = Path(sys.argv[1]).read_bytes()
    fixture = json.loads(Path(sys.argv[2]).read_text())
    rows, counts = [], {"attempted": 0, "matched": 0, "mismatched": 0}
    for case in fixture["cases"]:
        counts["attempted"] += 1
        got = run_case(elf, int(case["input"]))
        exp = case["expected"]
        if exp["status"] == "ok":
            match = got["status"] == "ok" and got["output"] == exp["output"]
        else:  # out_of_range
            match = got["status"] == "refused"
        counts["matched" if match else "mismatched"] += 1
        rows.append({"input": case["input"], "expected": exp, "got": got, "match": match})
    print(json.dumps({"path": "compiled ELF (sbpf-counter) in LiteSVM, account-state ABI",
                      "elf_bytes": len(elf), "counts": counts, "cases": rows}, indent=2))


if __name__ == "__main__":
    main()
