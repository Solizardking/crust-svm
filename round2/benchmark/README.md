# Paired local CU and ELF-size benchmark

This compares all four baseline examples with independent, matching Rust implementations
compiled by the official Solana platform `rustc` for **SBPFv3**. Results are local observations
on synthetic accounts. They are not proofs of the Rust implementation or measurements of a
deployed program. No RPC, wallet, secret, deployment, or funds are used.

The implementation and command are provided here. A result is a measurement only when
`results/.../run.json` has `completedUtc`, all four paired JSON reports exist, and every report
has `allAgree: true`. An incomplete run does not establish a compiler comparison.

The measured 2026-12-26 Windows run is retained in `results/paired-20261226-windows-final/`.
All 1,700 cases agreed: 480 accepted, 1,220 expected rejections, no rent exclusions and no
mismatches. See `STATUS.md` for the concise findings and the separate original-QA/retry logs.
The original QA passed before a Windows executable-path failure; after that path fix, the
benchmark-only retry completed with `--skip-check`. This history is explicit in its receipt.

## Pinned inputs and tools

| Item | Pin |
|---|---|
| crust-svm baseline | `227bdf925efd327585ab422a1485e68c552bdb52` |
| Lean | `leanprover/lean4:v4.36.0` |
| lean-svm | `33f257ee05a39de431ef708ec07268dea71042e1` from baseline `lake-manifest.json` |
| Other Lean dependencies | baseline `lake-manifest.json` |
| Host Rust | `1.97.1`, matching baseline harness |
| LiteSVM | `0.18.2`, exact runner requirement and baseline lockfile |
| Host dependencies | `runner/Cargo.lock`, copied from baseline harness lock with only local package renamed |
| Solana platform-tools | `v1.58`, actual Rust `1.95.0-dev` commit `1e20dd0d58d5fc0fda2a882f3638a337d51df93e`, LLVM `22.1.2` |
| SBF target | `sbpfv3-solana-solana`; both ELF headers must have `e_flags == 3` |
| Rust reference dependencies | none |

Official platform-tools release:
[v1.58](https://github.com/anza-xyz/platform-tools/releases/tag/v1.58).
The [Windows x86-64 archive](https://github.com/anza-xyz/platform-tools/releases/download/v1.58/platform-tools-windows-x86_64.tar.bz2)
contains the compiler and LLVM utilities. Use the corresponding official archive for Linux or
macOS. The Python script invokes that compiler directly; `cargo-build-sbf` and Solana CLI are
not prerequisites. The official
[cargo-build-sbf v4.6.0 source](https://github.com/anza-xyz/cargo-build-sbf/tree/cargo-build-sbf%40v4.6.0/cargo-build-sbf)
selects this same target for `--arch v3`. The actual compiler's complete `-Vv`, executable hash,
LLVM strip hash, exact command, source hashes and ELF hashes are written into `run.json`.
`platform-tools.json` also records the Windows archive's SHA-256 published on the official
release asset page, for checking the download before extraction.

## One rerun command

Install the pinned Lean and host Rust, Python 3, Git Bash (on Windows), and unpack the official
platform-tools archive. Make `lake`, host `cargo`, and Git available to the shell. From the
repository root:

```sh
python round2/benchmark/run.py --platform-tools /absolute/path/to/platform-tools
```

On Windows, paths with spaces need quotes. When tools are not on PATH:

```powershell
python round2/benchmark/run.py --platform-tools H:/tools/platform-tools --cargo H:/tools/rust/bin/cargo.exe --bash G:/soft/Git_2.53/bin/bash.exe --vcvars D:/tools/VC/Auxiliary/Build/vcvars64.bat
```

The command runs the unchanged `scripts/check.sh`, builds the paired runner with `--locked`,
builds and strips four Rust ELF files, replays both implementations through the unchanged
official harness, and runs the stricter paired comparison. Default output is
`round2/benchmark/results/local/`, ignored by Git. Pass `--output <directory>` to retain a named
measurement. The command fails on a loader error, ELF/vector hash mismatch, changed case,
wrong expected outcome, differing post-state, differing runtime classification, or changed
production source relative to the pinned baseline.
On Windows, the host LiteSVM runner needs the Visual C++ build tools and Windows SDK.
Use a Developer PowerShell or provide `--vcvars` as above; it sets the build environment only
for child processes. `--cargo-home` can point to an existing Cargo dependency cache. The runner
always uses its own `runner/target/`, so it does not write to the baseline harness's build output.

`--baseline-root <path>` can reuse another local worktree's compiler and generated vectors.
It still checks production source against the baseline. `--skip-check` reuses existing
artifacts without running `scripts/check.sh`; it is explicitly recorded as
`baselineCheckShRerun: false`. Such a run must be accompanied by separate evidence that the
unchanged check passed. The normal rerun command has no skip flag.

## What is held equal

`reference/src/lib.rs` independently implements the source in `examples/`. Each build selects
one feature (`counter`, `vault`, `ledger`, or `pool`) so unrelated programs are absent from its
ELF. Account field offsets, state sizes, Anchor-style discriminators, instruction byte lengths,
account count, writable/signer flags, owner checks, clock-key checks, initialization, close,
custom errors and checked `u64` arithmetic follow the pinned source. Checks and stores follow
the same order, so the first error and rollback behavior remain comparable.

The raw serialized account input walk also rejects duplicates and account data beyond 10 MiB,
as the baseline does. Clock handling reads the supplied synthetic Clock account, as the source
does. The reference does not add runtime invariant checks that the baseline treats as proof
assumptions. It does not remove source authorization, balance, supply-cap, slippage, or arithmetic
checks. No instruction is reduced to a successful-case-only toy.

This is a raw-ABI Rust reference, without an SDK, Anchor, allocator, logging or CPI. The
comparison therefore concerns these particular implementations and compiler settings. It
does not estimate the overhead of a typical SDK/Anchor application, compare formal verification
strength, establish general compiler superiority, or measure the other Crust dialect.
Review of the reference plus the sampled replays supports the equivalence claim for the
reported inputs; there is no formal all-input equivalence proof for this Rust code.

## Vector integrity stays enabled

The source vector file must match the SHA-256 of its original crust-svm ELF. The reference is
a different ELF and gets a **new explicitly bound artifact**. It preserves `schema`, `program`,
`programId`, and the complete `cases` array. Only `elfSha256` is changed to the reference ELF,
and a `binding` object records the exact source vector file hash and original ELF hash. This
does not claim crust-svm generated or verified the reference ELF.

Both ELF/vector pairs go through the unchanged `harness replay`. The paired runner then
checks both bindings again, verifies the source-file provenance, and requires exact equality
of the semantic cases. It never disables the baseline hash check. Hashing here only checks
ordinary file integrity; there is no search for collisions, preimages or any attack on hashing.

## Measurement method

For each stored case, the runner creates a fresh LiteSVM 0.18.2 for crust-svm and another for
rustc, loads one ELF, installs the same synthetic account keys/data/owners/lamports/flags,
and sends the same instruction data with the default compute budget. Signature verification
and blockhash checking are disabled, matching the baseline harness. Ephemeral local payer
keypairs and `airdrop` are only in-memory LiteSVM fixtures, with no external key files or
network calls. They do not authorize or submit any real transaction.

CU comes from LiteSVM's `compute_units_consumed` after execution, not from wall-clock timing.
Both accepted outcomes must match all expected account bytes and lamports. An expected
zero-lamport account must actually be deleted. Both rejected outcomes must return the exact
expected `InstructionError`. Only `InsufficientFundsForRent` on a source-success case is
excluded; both implementations must report the same exclusion, including account index.
Other runtime failures are mismatches. Excluded cases never contribute to accepted counts
or CU summaries. The report retains per-case classifications and CU for successful execution.

Per-instruction summaries show min, max, sum and **upper median** on the identical matched
successful cases. For sorted CU values the upper median is element `len / 2`, using zero-based
indexing, as in the original harness. No claimed CU result is derived from CPU wall time.
One pass is sufficient for a deterministic instruction count; reruns can check stability.
Hardware, OS, logical CPU count, CPU model/core counts when available, RAM and Python version
are recorded so the runtime setup is explicit. The host hardware is context, not a CU divisor.

Rust flags are `--crate-type cdylib --edition 2021 --target sbpfv3-solana-solana -C opt-level=3
-C lto=yes -C codegen-units=1 -C panic=abort -C overflow-checks=yes`, plus one feature. Arithmetic
errors are explicitly returned by `checked_*` operations; the panic handler is unreachable
on the intended runtime ABI. `llvm-strip --strip-all` (or the official Windows archive's
`llvm-objcopy --strip-all`) is applied to each reference ELF, matching
the deploy-artifact stripping convention. File size is the complete final ELF byte count,
including its container overhead. crust-svm already emits its final compact ELF directly;
its baseline output bytes are used without rewriting.
The crate name is fixed to `crust_equivalent_reference` and the compiler runs inside
`reference/` with relative source path `src/lib.rs`, avoiding a machine-specific source path.

Output files:

- `run.json`: tool/hardware/source/flag provenance and completion marker.
- `<program>.rust.so`: measured stripped Rust ELF.
- `<program>.rust.bound.vectors.json`: reference binding and unchanged cases.
- `<program>.paired.json`: every case classification plus per-instruction CU and counts.
- `summary.md`: actual ELF byte sizes and per-instruction matched-success CU table.
