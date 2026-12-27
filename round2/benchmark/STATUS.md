# Measured result

The four-program paired benchmark completed successfully on 2026-12-26. All **1,700** stored
cases agreed: **480 accepted, 1,220 rejected as expected, 0 rent exclusions, 0 mismatches**.
Every accepted result matched the expected account bytes and lamports; every rejected result
matched the expected error. Reference bindings and both ELF hash checks remained enabled.

The original `scripts/check.sh` printed `all checks passed` in the first coordinated run.
After that success, the benchmark script failed to locate the host `rustc` executable on
Windows. The script now resolves its absolute path using the child build environment.
The benchmark-only retry used `--skip-check` and exited **0**. It did not rerun the successful
original QA. The original log, including its later path failure, is retained separately.

A later optional failed-CU extension was stopped and removed. It had already overwritten the
previous directory's manifest and counter report. Those files were not manually reconstructed.
The original runner source was restored to its recorded hash, then a single fresh
`--skip-check` run completed in `results/paired-20261226-windows-final/`. This fresh directory is
the authoritative measurement. The old directory and interrupted log are history only.

## Evidence

- `results/paired-20261226-windows-final/summary.md`: measured ELF sizes and every instruction's CU.
- `results/paired-20261226-windows-final/run.json`: completion time, exact source/tool hashes,
  compiler flags, hardware and the explicit `baselineCheckShRerun: false` setting.
- `results/paired-20261226-windows-final/execution-evidence.json`: QA and retry provenance,
  log hashes, overall counts and per-program comparisons.
- `results/paired-20261226-windows-final/<program>.paired.json`: each case's classifications and
  successful execution CU, plus the complete per-instruction summaries.
  Rejected cases have `cu: null`; failed-execution CU is outside the agreed scope.
- `results/paired-20261226-windows-final/<program>.source.vectors.json` and `.crust.so`: exact copies
  of the measured baseline inputs and ELF, without changed hashes or cases.
- `results/paired-20261226-windows-final/<program>.rust.bound.vectors.json` and `.rust.so`: the
  independently bound reference inputs and measured ELF.
- `results/original-check-and-path-failure-20261226.log`: successful original QA followed by
  the Windows path failure; the overall first command exited 1 after QA passed.
- `results/paired-20261226-windows-final.log`: the successful benchmark-only retry.

Earlier static/build receipts remain as dated history. They do not replace these paired results.

## What the numbers say

| Program | crust-svm ELF bytes | rustc SBF ELF bytes | Rust minus crust-svm |
|---|---:|---:|---:|
| counter | 1,696 | 1,896 | +200 |
| vault | 3,352 | 3,512 | +160 |
| ledger | 3,952 | 3,864 | -88 |
| pool | 2,480 | 3,000 | +520 |

Both are final SBPFv3 ELF files. Rust symbol information was stripped with the official
`llvm-objcopy --strip-all`; this does not compress the code.

CU results have mixed winners. For example, `vault.shut` used **116 / 109** CU
(crust-svm / Rust), `ledger.transfer` used **153 / 139**, and `pool.swap_x_for_y` used
**153–157 / 207**. The complete table is in `summary.md`. CU is actual LiteSVM runtime work,
not CPU elapsed time. All summaries use the identical successful cases, 40 per instruction.

The machine was Windows 11, an Intel Core i5-13600K with 14 cores and 20 logical processors,
and 34,088,599,552 bytes of RAM. LiteSVM was 0.18.2; host Rust was 1.97.1. The pinned official
platform-tools v1.58 compiler identified as `rustc 1.95.0-dev (1e20dd0d5 2026-10-05)`,
LLVM 22.1.2. Full versions and hardware fields are in `run.json`.

These results support agreement on the stored synthetic cases. They do not prove all-input
equivalence of the Rust reference, compare typical SDK/Anchor overhead, or establish a general
compiler performance winner. The implementation preserves the source checks and account
layout; the full scope and limits are explained in `README.md`.
