# Milestone 1 results — Crust baseline execution

First actual execution of the Milestone 1 comparison protocol
(`docs/REPRODUCE.md`). Until this run, `sources.json` stood at
`research_baseline_not_executed` and `fixtures/increment.json` at
`expected_values_only_not_compiler_replayed`. This document records what
was executed, on which path, and what each result does and does not
establish. Source model, artifact checks, runtime observations, and
deployment correspondence are kept separate throughout, per the README
evidence policy. Nothing here is a deployment, a production claim, or a
performance-superiority claim. Lean-SVM results (or their absence) are
reported separately in §4 and do not transfer to Crust.

## 0. Environment and pins

- Host: Linux 7.0.0-58-generic, x86_64, AMD EPYC 9D25 (shared, loaded VM;
  all timings are indicative, not benchmarks).
- Python 3.12.3. Lean `leanprover/lean4:v4.36.0` (the toolchain pinned by
  both Crust and Lean-SVM at these commits).
- Crust checkout: Solizardking/Crust @
  `6ffbc23d3c6514e252601895eb850bfa5f950134` (the `sources.json`
  `native_implementation` pin), scratch clone outside this repo.
- Replay/solver dependencies, installed into an isolated venv exactly as
  the pinned repo's `GETTING_STARTED.md` documents (system pip is
  PEP-668 externally managed on this host):
  `solders==0.29.0` (from `native/requirements-replay.txt`) and
  `z3-solver==5.5.0`.

## 1. Crust counter — compile (compiler result)

Source: `native/examples/counter.crust` in the pinned Crust checkout —
the documented ordinary counter of `docs/FIRST-PROGRAM.md`. The whole
program is one function:

```crust
fn increment(value: u64) -> u64 { value + 1 }
```

Source sha256: `cafd35b6b42ba00e82dc0af411988b349461e2b8f72b86f8d1d65e0d161a4e44`

Command (run from the pinned Crust checkout root):

```bash
./crust compile native/examples/counter.crust --target sbpf-counter --out counter.so
```

Note what this target is, in the toolchain's own words
(`./crust build --list-targets`): `sbpf-counter` is a **fixed-lowering**
target that accepts only this one function shape; the native targets are
labelled "experimental; not a general Solana compiler". This milestone
therefore exercises the pinned compiler on its documented counter shape
only — it says nothing about compiling arbitrary Crust programs.

Results:

| measurement | value |
| --- | --- |
| exit code | 0 (every run) |
| artifact size | 272 bytes |
| artifact sha256 | `959e16ff326b1839d9f472c0848b04f34a4b0fc4d88ba6a03fd5f5bc1d38678a` |
| determinism | 4 consecutive builds produced the identical sha256 |
| compile wall time, first (cold) build | ≈ 0.25 s |
| compile wall time, warm builds | ≈ 0.20 s each (3 runs: 0.200–0.245 s) |

## 2. Crust counter — artifact check (artifact result, not a runtime result)

Command:

```bash
./crust verify-artifact counter.so --abi counter --spec counter.crust \
    --require-proved --out counter-receipt.json
```

With the documented dependencies installed:

```text
ELF 959e16ff326b1839d9f472c0848b04f34a4b0fc4d88ba6a03fd5f5bc1d38678a
replay: passed
symbolic: proved
bytecode_verified: True
on_chain_verified: false
```

Wall time ≈ 0.30 s per run (2 runs). Receipt schema
`crust/verify-artifact/v1`; solver z3 5.5.0; symbolic paths 2
(1 accepting, 1 rejecting). The receipt's own scope statement bounds the
claim: the symbolic verdict covers the ELF text under the declared
`counter` ABI and the modelled sBPF subset (64-bit ALU, unsigned/signed
jumps, 8/1-byte loads, 8-byte stores, internal calls). Explicitly **not
modelled**: compute units, other syscalls, CPI and sysvar accounts,
duplicate-account aliases, realloc above the declared length, the
runtime loader/fees/consensus, and source-to-bytecode correspondence.
`on_chain_verified: false` — no deployment correspondence is claimed.

The receipt also embeds a 3-case LiteSVM replay (inputs 0, 1, and
u64-max), all agreeing with the model: 0→1 and 1→2 accepted, u64-max
rejected with `InstructionErrorCustom(1)`.

Fail-closed behaviour, recorded for completeness: the same command run
**before** the dependencies were installed exited 0 but reported
`replay: unavailable (solders/LiteSVM is not installed)`,
`symbolic: unknown (z3-solver is not installed)`, and
`bytecode_verified: False`. Unknown stayed unknown; nothing was labelled
proved.

## 3. Increment fixture — runtime observations

Fixture: `fixtures/increment.json`, 12 synthetic cases. Semantics:
mathematical increment on a u64 input; a result outside u64 must be
rejected (the `18446744073709551615` case expects `out_of_range`).

Two genuinely different execution paths were run. They are reported
separately and must not be conflated.

### 3a. Compiled ELF executed in a local runtime (compiler + runtime result)

Path: the §1 ELF executed in LiteSVM (via solders 0.29.0), using the
compiled counter's own account-state ABI — the mapping is: fixture input
= the account's initial 8-byte little-endian u64 (signer + writable,
program-owned, 8-byte data), empty instruction data; fixture output =
the account's resulting u64 after one instruction. This harness is
modelled on the pinned repo's own `native/counter_replay.py` and is
included here as `results/run_increment_fixture.py` so the run replays
exactly. The ABI mapping is an adapter judgement, recorded here; the
fixture itself remains backend-abstract.

| input | expected | observed | CU | match |
| --- | --- | --- | --- | --- |
| 0 | ok 1 | ok 1 | 19 | yes |
| 1 | ok 2 | ok 2 | 19 | yes |
| 2 | ok 3 | ok 3 | 19 | yes |
| 41 | ok 42 | ok 42 | 19 | yes |
| 255 | ok 256 | ok 256 | 19 | yes |
| 256 | ok 257 | ok 257 | 19 | yes |
| 4294967295 | ok 4294967296 | ok 4294967296 | 19 | yes |
| 4294967296 | ok 4294967297 | ok 4294967297 | 19 | yes |
| 9223372036854775807 | ok 9223372036854775808 | ok 9223372036854775808 | 19 | yes |
| 9223372036854775808 | ok 9223372036854775809 | ok 9223372036854775809 | 19 | yes |
| 18446744073709551614 | ok 18446744073709551615 | ok 18446744073709551615 | 19 | yes |
| 18446744073709551615 | out_of_range | refused: `InstructionErrorCustom(1)`, account data unchanged | 17 | yes |

Counts for this path: **attempted 12, matched 12, mismatched 0,
refused 1 (the u64-max case, as expected), excluded 0.**

Supporting observation: the pinned repo's own replay script
(`PYTHONPATH=. python3 native/counter_replay.py counter.so`, same
LiteSVM/solders) passed its 9 built-in rows (inputs 0, 41, u64-max−1
accepted at 19 CU; u64-max and five ABI-abuse variants — non-signer,
non-writable, extra account, wrong data length, foreign owner — each
rejected with `Custom(1)` or `ExternalAccountDataModified` as the
script expects).

Compute units are LiteSVM-local measurements for these inputs only
(milestone item 2 asks that accepted-case compute be measured
separately; these are that measurement, not a fee or network claim).

### 3b. Crust source evaluator (evaluator result — NOT a compiler result)

Path: `./crust eval native/examples/counter.crust increment '[<input>]'`
at the same pin — the Crust SDK sandbox evaluator over the typed IR
(checked-u64 source semantics), emitting a
`crust/sdk-sandbox-receipt/v1` receipt per call. This path never touches
the compiler or the ELF; it is included because it is the other
execution path that genuinely exists at the pin, and its agreement is
source-level evidence only.

All 12 cases agreed with the fixture: the 11 in-range inputs returned
the expected outputs (exit 0, fuel_consumed 3 each), and input
`18446744073709551615` was refused with the typed error
`ArithmeticOverflow` / `CSB-E005` (exit 1, receipt still emitted).

Counts for this path: **attempted 12, matched 12, mismatched 0,
refused 1 (expected), excluded 0** — as evaluator results, kept distinct
from §3a.

## 4. Lean-SVM side (reference only — best effort)

Both pins were cloned into scratch directories and checked out at the
exact `sources.json` commits (upstream `2a4e1856…`, fork `33f257ee…`).
Both pin Lean `leanprover/lean4:v4.36.0`, which this host has. The
upstream counter is `Examples/Counter.lean` (`Examples.Counter.
entrypoint`); its documented build (from the repo's own
`scripts/build-and-test.sh`) is:

```bash
lake build
lake exe lean-svm build Examples.Counter Examples.Counter.entrypoint -o build/counter.so
```

Attempt (upstream pin only): `lake build lean-svm Examples` was run
under a 25-minute timebox on this host. The build progressed through
target 266 of 813 before failing on a host resource limit, verbatim:

```text
error: unable to open output file '.../LeanSVM/Compiler/Lower.c.o.export': 'No space left on device'
error: external command '.../bin/clang' exited with code 1
```

This host's `/tmp` is a 512 MB tmpfs and the build tree exhausted it
(the home volume was also at ~100% throughout). No `lean-svm`
executable and no counter ELF were produced, so **no Lean-SVM counter
execution took place in this milestone**. The build log did show the
project's own hygiene/axiom audit lines passing for 29 modules before
the failure; that is the upstream build's own output, recorded here as
an observation, not as a result verified by this project.

Fork pin: inspected (it is a merge of upstream with additions) but its
build was **not attempted** — the upstream attempt consumed the
secondary timebox and the same disk limit applies.

Counts for the Lean-SVM side: **attempted 1 build (upstream),
completed 0; fork builds attempted 0; fixture cases compared 0 —
excluded 12, justified**: no Lean-SVM artifact exists to compare
against, and (see the caveat below) the ABI differs, so the fixture cases are
**not comparable** this milestone rather than failed. A future attempt
needs a host with several GB of free build space and either an
ABI adapter or a Lean-SVM-side fixture written against its own
init/inc/add account layout.

Independent of §4's outcome, the standing caveat applies: the two
counters are not the same program. Crust's pinned counter is a
single-instruction, account-state checked increment (272-byte ELF).
Lean-SVM's `Examples.Counter` is a multi-instruction (init / inc / add),
owner- and size-hardened program with a different ABI, so fixture cases
cannot be replayed against it without an adapter; per `docs/REPRODUCE.md`
such cases are reported as not comparable rather than forced.

## 5. Counts summary (Milestone 1, Crust side)

| item | attempted | passed / matched | refused | excluded |
| --- | --- | --- | --- | --- |
| Counter compile (deterministic rebuilds) | 4 | 4 | 0 | 0 |
| Artifact check (`verify-artifact --require-proved`) | 2 (with deps) | 2 (`bytecode_verified: True`, scoped as in §2) | 0 | 0 |
| Fixture via compiled ELF in LiteSVM | 12 | 12 | 1 (expected, u64-max) | 0 |
| Fixture via source evaluator (not a compiler result) | 12 | 12 | 1 (expected, u64-max) | 0 |
| Repo's own counter replay rows | 9 | 9 | 5 rejections among them, all as expected | 0 |

Status updates that this execution backs:

- `sources.json`: the Crust pin has now been executed end-to-end
  (compile → artifact check → local runtime), so the manifest status no
  longer reads "not executed" for the Crust source. The Lean-SVM pins'
  execution state is whatever §4 records — the status text says exactly
  that and nothing more.
- `fixtures/increment.json`: the fixture has been replayed against the
  compiled Crust counter ELF in LiteSVM (12/12) and, separately, through
  the Crust source evaluator (12/12). Its status now says so, naming
  both paths.

## 6. Exact replay commands

From a fresh checkout of this repo and a scratch checkout of Crust at
the `sources.json` pin (`6ffbc23d…`):

```bash
# dependencies (isolated venv; documented in Crust's GETTING_STARTED.md)
python3 -m venv /tmp/crust-svm-venv
/tmp/crust-svm-venv/bin/python -m pip install --only-binary=:all: \
    -r <crust-pin>/native/requirements-replay.txt
/tmp/crust-svm-venv/bin/python -m pip install z3-solver==5.5.0
export PATH="/tmp/crust-svm-venv/bin:$PATH"

# 1. compile the documented counter (expect 272 bytes, sha256 959e16ff…)
cd <crust-pin>
./crust compile native/examples/counter.crust --target sbpf-counter --out /tmp/counter.so
sha256sum /tmp/counter.so

# 2. artifact check (expect: replay passed, symbolic proved, bytecode_verified: True)
./crust verify-artifact /tmp/counter.so --abi counter --spec counter.crust \
    --require-proved --out /tmp/counter-receipt.json

# 3. the repo's own counter replay (expect 9 cases passed)
PYTHONPATH=. python3 native/counter_replay.py /tmp/counter.so

# 4. the 12-case fixture against the compiled ELF in LiteSVM (expect 12/12)
python3 <this-repo>/results/run_increment_fixture.py /tmp/counter.so \
    <this-repo>/fixtures/increment.json

# 5. the same 12 cases through the source evaluator (NOT a compiler result)
./crust eval native/examples/counter.crust increment '[41]'   # and each other input
```

No signing, RPC, deployment, wallet, or funds were involved at any
point. Research only, unaudited.
