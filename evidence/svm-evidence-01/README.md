# SVM-EVIDENCE-01: local evidence review

Two pinned revisions, checked and reported separately, with one counter written for this review
([turnstile.crust](turnstile.crust)):

| Label | Revision | What was reviewed |
|---|---|---|
| `pr24` | `789e291a5863cb09e270950e46e025b42acc62b3` (#24) | the receipt inventory helper |
| `pr8` | `833a98946b62a8f9f50700e087a203af7c9d83ca` (#8) | the documented proof assumptions |

Nothing here is a claim about deployed code or protocol security. No network target, key, wallet,
deployment, signing or broadcast was involved.

## Hosts and toolchain

- Builds, proofs and replay: Linux x86_64, GitHub-hosted `ubuntu-26.04` image.
  elan 4.5.0, Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Lake 5.0.0,
  rustc and cargo 1.97.1 (replay harness), Python 3.14.4.
  [Run on a fork](https://github.com/chenyiheng162-byte/crust-svm/actions/runs/52324148823).
- Inventory unit tests and the three changes, repeated: macOS arm64, Python 3.9.6.
  No Lean or Rust build was done on macOS.
- Each revision was built in two separate jobs, each with a fresh checkout and no build cache.

## Commands

From a checkout of the branch that holds this directory:

```sh
git fetch https://github.com/Solizardking/crust-svm pull/24/head pull/8/head
git worktree add ../pr24 789e291a5863cb09e270950e46e025b42acc62b3
git worktree add ../pr8  833a98946b62a8f9f50700e087a203af7c9d83ca
evidence/svm-evidence-01/run.sh ../pr24 ../out-pr24
evidence/svm-evidence-01/run.sh ../pr8  ../out-pr8
```

[run.sh](run.sh) lists every command, and each log in `logs/` starts with the command it ran.
In the logs, `<src>` is the checkout, `<out>` the output directory and `<evidence>` this directory.

## Results: `pr24` (789e291)

| Check | Result | Log in `logs/pr24/` |
|---|---|---|
| `lake build` (includes the repository's axiom guard, `CrustSVM/Audit.lean`) | passed | `lake-build.log` |
| `lake test` (126 `ok` lines) | passed | `lake-test.log` |
| `check --deny-warnings`, `build` (six build checks) | passed | `check.log`, `build.log` |
| Lean kernel verdict: `verify` (11/11 obligations, image identical) | passed | `verify.log` |
| `#print axioms turnstile.verified`: `propext`, `Classical.choice`, `Quot.sound` | passed | `axioms.log` |
| LiteSVM replay, 440 vectors: 120 accepted, 320 rejected as expected, 0 mismatched | passed | `test.log`, `replay.log` |
| Six inventory unit tests | passed | `unit-tests.log` |
| Inventory report on the example: identity `matched` | passed | `inventory.log` |
| Source changed (`limit > 0` to `limit > 1`): reported `source digest mismatch` | passed | `mutations.log` |
| Core text changed (one bit): reported `core digest mismatch` | passed | `mutations.log` |
| ELF changed (one bit): reported `elf digest mismatch` | passed | `mutations.log` |
| Second clean build gives the same hashes | passed | `SHA256SUMS.build1`, `.build2` |
| Independent re-check of compiled proofs with `lean4checker` | not run | |
| `harness increment` fixture and the repository's example programs | not run | |

For each of the three changes, the other two files were left as built. The inventory report itself
prints `proof_validity: not_checked` and `runtime_replay: not_run`. The kernel and replay rows above
come from separate commands.

## Results: `pr8` (833a989)

| Check | Result | Log in `logs/pr8/` |
|---|---|---|
| `lake build` (includes the axiom guard) | passed | `lake-build.log` |
| `lake test` (132 `ok` lines) | passed | `lake-test.log` |
| `check --deny-warnings`, `build` | passed | `check.log`, `build.log` |
| Lean kernel verdict: `verify` (14/14 obligations, image identical) | passed | `verify.log` |
| `#print axioms` for `turnstile.verified`, `verified_on_chain`, `check_sound`: the three standard axioms | passed | `axioms.log` |
| LiteSVM replay, 440 vectors: 120 accepted, 320 rejected as expected, 0 mismatched | passed | `test.log`, `replay.log` |
| Second clean build gives the same hashes | passed | `SHA256SUMS.build1`, `.build2` |
| Independent re-check with `lean4checker` | not run | |
| `harness increment` fixture, example programs, the expected example hashes in the audit guide | not run | |

The three extra obligations compared with `pr24` are the generated `open.keeper_signed`,
`enter.keeper_signed` and `leave.keeper_signed`.

## Hashes (SHA-256)

Identical in both builds. Source, Core, ELF, IDL and vectors are also identical across the two
revisions for this example. The receipts differ because `pr8` lists three more obligations.

| File | SHA-256 |
|---|---|
| `turnstile.crust` | `beac31b59aa4396ab2464bfc0dd7b01f7de6fe6ea63816115c6ac243b4834371` |
| Core text ([logs/core.txt](logs/core.txt)) | `800f3e19af4f6a690e0999714a3ba7558005fd79c7a9e168730e0cca582c1df4` |
| `turnstile.so` (2480 bytes, 257 instructions) | `56a49a2588c730f627468297ce8b8d7c6956c70bbcb335ab80748dde035f3280` |
| `turnstile.receipt.json`, `pr24` | `63c2192b5c697027f73430a4cba9af7826b41b9926840a4ca70e9e9b8fab9ea6` |
| `turnstile.receipt.json`, `pr8` | `489298f890c4460e1f8f10e11deacfd6121f456282af8137e9f3b7b8e972591c` |
| `turnstile.json` (IDL) | `f086e1054b8b8bf6913eb282f323a73add4b0cc449f6cae98e46f7f80515420a` |
| `turnstile.vectors.json` | `a5bddaf2007828df9c0107da781fe27f70d65bd9ae7b300d5d4820adbff5a13d` |

The receipt's `source`, `core` and `elf` digests equal the first three rows.

## Assumptions documented at `833a989`, and the evidence for each

Sources: `docs/AUDIT.md`, `docs/ARCHITECTURE.md` ("Trusted base") and `README.md`
("What is not") at that revision. "Partial" means the evidence covers some inputs or one part of
the statement. "Missing" means this review produced no evidence either way. It does not mean the
assumption is false.

| Assumption or known gap | Evidence in this review | Status |
|---|---|---|
| `check_sound`, `verified_on_chain` are proved with only the three standard axioms | Build with `Audit.lean`; `axioms.log` | present |
| The theorem statements mean what the documents say | Statement printed in `axioms.log`; meaning not reviewed | missing |
| `InputOk`: 4096-byte stack, input pointer below 2^40, no private region | None for a real runtime | missing |
| The checker runs as compiled Lean, so Lean's compiler and runtime are trusted | The build reports its six checks as `ok`; no independent checker | missing |
| Parser and elaborator are unverified | `lake test`; I compared `logs/core.txt` with the example by reading it. The elaborator was not reviewed | partial |
| Core semantics and input layout match the runtime | 440 replay vectors, 0 mismatched | partial |
| lean-svm's sBPF model, ELF loader, validator client match reality | Same replay, LiteSVM only | partial |
| Specification semantics, and the informal argument that invariants hold on chain | None | missing |
| `prove` cannot be made to report a false success (proof files run in-process) | `lake test`: `sorry`, extra axiom, forged `verified` and swapped program are rejected. No new attack tried | partial |
| The artifact checker rejects other images | `lake test`: every one-bit change at 1064 ELF positions, a truncated ELF and three other programs are rejected (its own small program) | partial |
| Solana runtime loading, serialization, commit and rollback | LiteSVM observation only | missing |
| G1: an `Account` clause does not imply a signature | `lake test`: unchecked signature clause not provable, checked one provable. The three `keeper_signed` obligations of the example are proved. The limitation for plain `Account` clauses was not probed further | partial |
| G2: the theorem's memory never faults | None; replay passing does not show the absence of out-of-region access | missing |
| G3: unmentioned changes are not reported | Not probed | missing |
| G4: clauses hold on success only | Every instruction of the example succeeded in testing (1504, 381, 786), so its clauses were exercised. The always-failing case was not probed | partial |
| G5: specification language edge cases | Not probed | missing |
| G6: proof files are not sandboxed | Not probed; `CrustSVM/Prover.lean` reads as running them in-process | missing |
| G7: `init` is not atomic with account creation | `lake test` rejects a second `init`; front-running by another initializer not probed | missing |
| G8: compute units, rent, transaction size, locks, loader, feature set not modelled | Replay observed 78, 95 and 101 CU for accepted `open`, `leave`, `enter`; signature verification is off in the harness | missing |
| G9: the tester shares the frontend | Harness header says expected values come from the same Lean semantics; no independent oracle was run for this example | missing |
| G10: `Clock` data length and signed `unix_timestamp` | Not probed | missing |
| G10: per-clause `proved` line for a hand-written theorem of the wrong type | Not probed | missing |
| G10: no lint for an unused second `Signer` | Not probed | missing |
| G10: lamports moved back after `close` | Not probed (`lake test` covers the close tombstone, not this) | missing |

## Observations on the inventory helper (`789e291`)

Neither one contradicts what `docs/RECEIPT-INVENTORY.md` promises.

1. A receipt whose top level is not a JSON object ends in a traceback instead of the
   `inventory failed:` message. It still exits 1.

   ```sh
   echo '[]' > r.json; : > s; : > c; : > e
   python3 scripts/receipt_inventory.py r.json s c e
   # AttributeError: 'list' object has no attribute 'get'
   ```

2. A receipt written by hand is reported as `matched` if its digests agree with the files, even with
   three empty files, `"obligations": []` and any `compiler` string. The documentation says matching
   a self-supplied receipt authenticates nothing; readers should not drop that sentence when quoting
   a `matched` result.

## Limitations

- A matching receipt is not a proof. The helper compares three files with digests in a file it does
  not authenticate. It does not derive the Core text from the source or the ELF from the Core text.
- The kernel verdict covers the elaborated program and the listed clauses, not anything the clauses
  leave out, and not the parser.
- Replay is 440 sampled inputs in LiteSVM with signature verification and blockhash checks off.
  It is not a proof and not a validator.
- The two builds used the same OS image and architecture. They show repeatability there, not
  reproducibility across platforms, which belongs to #3.
- Rust 1.97.1 builds only the replay harness; the ELF comes from the Lean compiler.
- The example is small: three instructions and one account type. It has no `Clock`, `close` or
  lamport movement.
- I did not audit lean-svm, the elaborator or the proofs.
- Dependencies were downloaded during the build (Lake packages and crates pinned by the lock files).
