# Crust-SVM Baseline Reproduction (SVM-A) & Upstream Compatibility Matrix (SVM-B)

Machine-readable receipt: [`evidence/svm-a-b-x86_64-2026-12-30.json`](../evidence/svm-a-b-x86_64-2026-12-30.json).

Independent Crust-SVM engineering record; not affiliated with or endorsed by upstream `aeyakovenko/lean-svm` maintainers.

## SVM-A: Linux x86_64 baseline reproduction (`aee567ed`)

- **Host:** Linux x86_64, 8 vCPU, 15 GiB RAM, Lean `4.36.0` (`611c117`), Lake `5.0.0`.
- **Pinned dependency:** `Solizardking/lean-svm@33f257ee05a39de431ef708ec07268dea71042e1`.
- **`lake build CrustSVM crust-svm tests`:** PASS.
- **`lake test`:** PASS.
- **`lake build CrustSVM.Audit`:** PASS — `CrustSVM.check_sound`, `CrustSVM.verified_on_chain`, and `CrustSVM.obligation_of_wp` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Negative control (1-bit flip on `build/counter.so`, SHA-256 `ffa4063f…`):** `crust-svm verify` REFUSED (exit 1).
- **LiteSVM Rust harness (`harness/cargo build --locked` with `rustc 1.101.0`):** **PASS** (230.35 s wall, 3,070.2 MiB RSS). Replayed all **2,340 baseline vectors** across all 5 examples (`counter` 260, `vault` 560, `ledger` 570, `pool` 310, `inventory` 640) with **0 mismatched, 0 excluded**, plus `increment` fixture **12/12 cases agree**. (Initial system `rustc 1.85.1` failed on `solana-*-4.3.2` requiring `>= 1.97.1`; resolved with `rustup toolchain install stable`.)

| Example | ELF Bytes | SHA-256 | Obligations (kernel-checked) | Build (s) | Verify (s / MiB) |
|---|---:|---|---|---:|---:|
| `counter` | 1,696 | `12e06fcb5567ac18137a16573ce0ce44b1cffba0f4252ec728e2ce3d83563a47` | 4/4 | 1.32 | 2.13 / 1,744.7 |
| `vault` | 3,352 | `b1fc7b76521ebb4ba0e1557612ac82b96c751d3d7a8f0752f4d620bbbbd3a5be` | 13/13 | 19.65 | 10.21 / 1,782.1 |
| `ledger` | 3,952 | `71421645011707ee9caaebbb245d23a81eb9cbb1786adfbdcafac863a93d1a4f` | 12/12 | 21.65 | 12.35 / 1,791.8 |
| `pool` | 2,480 | `fcf89da564c7bc0d745b592f099afae93548f81b3cc0eabe17b1dea856c9e6b2` | 7/7 | 7.00 | 5.65 / 1,775.8 |
| `inventory` (`#17`) | 4,360 | `178157892b89ab94a8bb1fc52662cc45d2af57a9e75590c16873fafd9eac25df` | 14/14 | 14.07 | 11.03 / 1,810.7 |

Note: `receipt created` (by `crust-svm build`) is distinct from `proof checker executed` (by `crust-svm verify`, which kernel-checks all 50/50 obligations with no extra axioms).

## SVM-B: Fork (`33f257ee`) vs Upstream (`25f0dc1e`) compatibility matrix

1. **Fork provenance:** `Solizardking/lean-svm@33f257ee` is merged from upstream `1efcae0` plus fork-only Falcon-512 / FN-DSA-512 post-quantum verifier proofs and a CI workflow. **`CrustSVM` does not import any fork-only Falcon/FN-DSA modules or `iris`/`batteries`/`Qq`.**
2. **Exact `CrustSVM` import surface (4 modules only):** `LeanSVM.Compiler.CertifiedIR`, `LeanSVM.Compiler.CompileProofs`, `LeanSVM.Compiler.Proofs`, `LeanSVM.Sha256`.
3. **Live disposable A/B against `aeyakovenko/lean-svm@25f0dc1e`:** Failed at two exact sites:
   - `CrustSVM/Lower.lean:19`: `Unknown constant LeanSVM.Compiler.CompileProofs.SolanaExpr` — upstream commit `3f43b6c9` (`#124`) removed the `SolanaProg` / `compileSolanaProg` front end in favor of direct `SbfIR` (`evalIRProg`) lowering.
   - `CrustSVM/Admissible.lean:25,43,71,73`: `unsolved goals` / `Type mismatch` on `ordinary_admissible` against updated `CertifiedIR`.
4. **Migration path:** Lowering `Core.Program` directly to `LeanSVM.Compiler.Program` (`SbfIR`) and updating `Admissible.lean` will allow `crust-svm` to depend directly on upstream `aeyakovenko/lean-svm` and drop the fork pin plus transitive `iris`/`batteries`/`Qq` dependencies. Existing ELFs and receipts remain preserved until requalified.
