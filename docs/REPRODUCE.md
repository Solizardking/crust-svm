# Reproducing the results

`scripts/check.sh` runs everything below and exits non-zero on any failure. No wallet, RPC endpoint,
key or deployment is involved.

| Step | Evidence it gives | Covers |
|---|---|---|
| `lake build` | The theorems hold, with the audited axioms | all programs, all admissible inputs |
| `lake test` | The frontend rejects bad programs; the checker rejects every one-bit change to an ELF; the prover rejects `sorry`, axioms and swapped programs | listed cases |
| `crust-svm verify f.crust f.so` | The specification is proved and the file is byte for byte what this compiler emits | one program, all admissible inputs |
| `crust-svm test f.crust` | No counterexample among the generated inputs | sampled inputs, source semantics |
| `harness replay` | The ELF and the source semantics agree in LiteSVM | sampled inputs, real runtime code |
| `harness increment` | `fixtures/increment.json` holds for the compiled counter | 12 cases |

Keep these apart when quoting results. A replay is not a proof, and a proof says nothing about
compute units or about what is deployed at an address. To compare with a deployed program, dump it,
strip any trailing zero padding, and pass it to `verify`.

The vector file records the SHA-256 of the ELF it was written for, and the harness refuses any other.
Vectors that leave an account below the rent-exempt minimum are reported as excluded, not passed.

Toolchain: Lean from `lean-toolchain`, Rust from `harness/rust-toolchain.toml`, dependencies from
`lake-manifest.json` and `harness/Cargo.lock`. Output is deterministic for a given compiler version.

No comparison with Lean-SVM, Crust or rustc has been run, so none is claimed.

## Cross-platform reproduction & leanchecker audit

**Round 2 (`crust-svm`).** Proposed reward: **0.25 SOL (or USDC equivalent)** for one qualifying submission, subject to maintainer activation before work counts toward payment. No escrow or automatic payout is in place.

Baseline: [`Solizardking/crust-svm` PR #2](https://github.com/Solizardking/crust-svm/pull/2), merged to `main` at [`227bdf9`](https://github.com/Solizardking/crust-svm/commit/227bdf925efd327585ab422a1485e68c552bdb52). Reproduction steps: [`docs/REPRODUCE.md`](https://github.com/Solizardking/crust-svm/blob/227bdf925efd327585ab422a1485e68c552bdb52/docs/REPRODUCE.md). Toolchain: Lean 4.36.0 (`lean-toolchain`), LiteSVM 0.18.2 (`harness/Cargo.toml`).

### Goal

Independently reproduce the results of PR #2 on a clean machine and audit the two core theorems with an external kernel checker.

### Scope

1. On a clean **Linux, macOS or Windows** machine (WSL counts as Linux; say which), clone `227bdf9` and run `scripts/check.sh` end to end. Record OS, CPU, tool versions, wall time and exit code.
2. Confirm the emitted ELF files for all four examples (`counter`, `vault`, `ledger`, `pool`) are deterministic: record their SHA-256 hashes, rebuild from a clean `.lake`/`build` directory, and compare. Compare with the hashes recorded in the vector files where available.
3. Confirm the LiteSVM replay covers **1,700 generated vectors** across the four examples with 0 mismatches, plus the **12 `fixtures/increment.json`** cases.
4. Run an external kernel check on `CrustSVM.check_sound` and `CrustSVM.verified_on_chain` with `leanchecker --fresh` and/or `leanchecker --paranoid` (or the equivalent `lean4checker` build for Lean 4.36.0), and paste `#print axioms` output showing only `propext`, `Classical.choice` and `Quot.sound`.
5. Submit a reproducible receipt PR adding your report under e.g. `evidence/reproduction/<your-handle>.md`, with logs. **A well-documented failure qualifies too.**

### Acceptance

- The receipt lists commands, versions, hashes, vector counts and checker output, and can be re-run by a maintainer.
- Limits are stated honestly (a replay is not a proof; proofs say nothing about compute units or deployed programs).

### How to claim

1. **Ask for activation before starting.** Comment on this issue with your plan and a link to your fork of [`Solizardking/crust-svm`](https://github.com/Solizardking/crust-svm) before you start, so work is not duplicated. A slot counts as claimed only after a maintainer activates you here.
2. **Star & fork gate.** To claim a bounty and receive payout via `bounty.crust.trade/claim`, you must **star and fork** [`Solizardking/Crust`](https://github.com/Solizardking/Crust) (and link your fork in your claim comment).
3. **Submit your work** as a pull request from your fork of `Solizardking/crust-svm` against `main`, and link the PR here.
   - Contributions are licensed under **Apache-2.0**, the license of this repository.
   - Every commit needs a `Signed-off-by` line (`git commit -s`).
   - Disclose any use of AI tools in the PR description, and say what you checked yourself.
   - Include exact pins (commit, Lean, Rust, LiteSVM versions), commands, hashes and honest scope limits.
4. **Review.** A maintainer reviews the submission and posts acceptance on this issue.
5. **Get paid.** After acceptance, submit your payout address at [bounty.crust.trade/claim](https://bounty.crust.trade/claim) (or DM @crustlanguage on X). Never post wallet addresses, keys or seed phrases in a public thread.

Deadline for this slot: **2027-01-06**.

Live board: [bounty.crust.trade](https://bounty.crust.trade) (Round 2, slot `crust-svm-1`).
