# crust-svm-1 reproduction & leanchecker audit — boopy253 (native macOS arm64)

Slot `crust-svm-1` ([crust-svm#3](https://github.com/Solizardking/crust-svm/issues/3)), baseline
[`227bdf925efd327585ab422a1485e68c552bdb52`](https://github.com/Solizardking/crust-svm/commit/227bdf925efd327585ab422a1485e68c552bdb52).
All commands below were run locally on the machine described here; logs are in
[`boopy253/`](boopy253/).

## Result summary

| Check | Result |
| --- | --- |
| `scripts/check.sh` on native macOS arm64 (clean clone at `227bdf9`) | **exit 0**, wall time **361.65 s** (run 1) |
| `scripts/check.sh` after deleting `.lake/build`, `build`, `harness/target` | **exit 0**, wall time **317.90 s** (run 2, harness-pinned Rust 1.97.1) |
| Four emitted ELFs vs clean rebuild | **byte-identical**; all 16 `build/` files identical between run 1 and run 2 |
| ELF SHA-256 vs `elfSha256` recorded in vector files | **4/4 match** |
| LiteSVM 0.18.2 replay | **1,700 vectors** (260 counter + 570 ledger + 310 pool + 560 vault), **0 mismatched**, **0 excluded** |
| `fixtures/increment.json` | **12/12** cases agree |
| `leanchecker --fresh` on `CrustSVM.Pipeline` and `CrustSVM.Spec` | **exit 0** (silent success) |
| `leanchecker --paranoid --fresh` on `CrustSVM.Pipeline` and `CrustSVM.Spec` | **exit 0** (silent success) |
| `#print axioms CrustSVM.check_sound` / `CrustSVM.verified_on_chain` | only `[propext, Classical.choice, Quot.sound]` |
| Negative controls | mutated ELF and swapped `ensures` clause both rejected |

## Environment

- **OS:** macOS 27.2.1 (build 26B131), Darwin 27.2.0 arm64
- **CPU:** Apple M5, 10 logical cores
- **Memory:** 16 GiB
- **Lean:** Lean 4.36.0, arm64-apple-darwin24.6.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (from `lean-toolchain`; mise installation)
- **Lake:** 5.0.0-src+611c117 (Lean 4.36.0)
- **leanchecker:** Lean 4.36.0 toolchain `bin/leanchecker`
- **LiteSVM:** 0.18.2 (from `harness/Cargo.lock`)
- **Rust / Cargo:** run 1 used `rustc 1.100.1` / `cargo 1.100.1` because the shell environment had `RUSTUP_TOOLCHAIN=stable`, overriding `harness/rust-toolchain.toml`; run 2 used the pinned **`rustc 1.97.1` / `cargo 1.97.1`** selected from `harness/rust-toolchain.toml` with real rustup proxies. Both produced identical build artifacts.
- **Node / Python / Git:** Node v26.15.0, Python 3.15.3, git 2.54.0 (Apple Git-157)
- Full environment capture: [`boopy253/env.txt`](boopy253/env.txt)

No RPC, wallet, key, signature or deployment was involved.

## Exact commands

```sh
# 1. Fresh checkout at the baseline
git clone https://github.com/Solizardking/crust-svm && cd crust-svm
git checkout 227bdf925efd327585ab422a1485e68c552bdb52
git rev-parse HEAD   # -> 227bdf925efd327585ab422a1485e68c552bdb52

# 2. Run 1: full check script (harness/target/cargo build was already running in parallel)
/usr/bin/time -p bash scripts/check.sh > check-run1.log 2>&1; echo "EXIT:$?" >> check-run1.log

# 3. Lean checker audit (4 passes, all exit 0)
lake env leanchecker --fresh CrustSVM.Pipeline
lake env leanchecker --paranoid --fresh CrustSVM.Pipeline
lake env leanchecker --fresh CrustSVM.Spec
lake env leanchecker --paranoid --fresh CrustSVM.Spec

# 4. Axioms
cat > /tmp/print-axioms.lean <<'EOF'
import CrustSVM
#print axioms CrustSVM.check_sound
#print axioms CrustSVM.verified_on_chain
EOF
lake env lean /tmp/print-axioms.lean

# 5. Clean rebuild: remove Lean build, generated build dir and harness target
rm -rf .lake/build build harness/target
# Rust 1.97.1 selected by harness/rust-toolchain.toml (real rustup proxies on PATH)
env -u RUSTUP_TOOLCHAIN PATH="$HOME/.local/share/cargo/bin:$PATH" \
  /usr/bin/time -p bash scripts/check.sh > check-run2-clean-rebuild.log 2>&1
echo "EXIT:$?" >> check-run2-clean-rebuild.log

# 6. Compare every build/ file hash between runs and against vector receipts
find build -maxdepth 1 -type f -exec shasum -a 256 {} + | sort -k2 > build-hashes-run2.txt
diff -u build-hashes-run1.txt build-hashes-run2.txt   # empty
for n in counter ledger pool vault; do
  shasum -a 256 build/$n.so
  jq -r .elfSha256 build/$n.vectors.json
done

# 7. Negative controls
cp build/counter.so /tmp/counter-mutated.so   # then flip byte 848 (0x15 -> 0x14)
.lake/build/bin/crust-svm verify examples/counter.crust /tmp/counter-mutated.so     # exit 1
harness/target/debug/crust-svm-harness replay /tmp/counter-mutated.so build/counter.vectors.json  # exit 1
sed 's/counter.count == old(counter.count) + by/counter.count == old(counter.count) + by + 1/' \
  examples/counter.crust > /tmp/counter-swapped.crust
.lake/build/bin/crust-svm verify /tmp/counter-swapped.crust build/counter.so        # exit 1
```

Full command outputs are in [`boopy253/check-run1.log`](boopy253/check-run1.log) and
[`boopy253/check-run2-clean-rebuild.log`](boopy253/check-run2-clean-rebuild.log).

## Reproduction details (run 1 and clean rebuild)

- **Run 1** (`check-run1.log`): `lake build CrustSVM crust-svm tests`, `lake test`, harness build,
  then `check` / `build` / `verify` / `test` / harness `replay` for `counter`, `ledger`, `pool`,
  `vault`, and the `increment` fixture. Exit 0, `real 361.65`, `user 683.00`, `sys 90.65`, final
  line `all checks passed`.
- **Run 2** (`check-run2-clean-rebuild.log`): deleted `.lake/build`, `build/` and `harness/target/`
  first; the working tree was clean (`git status --porcelain` empty). Rust 1.97.1 from
  `harness/rust-toolchain.toml` rebuilt the harness, then the whole suite ran again. Exit 0,
  `real 317.90`, `user 447.91`, `sys 31.21`, final line `all checks passed`.
- `diff -u build-hashes-run1.txt build-hashes-run2.txt` is empty: every file under `build/`
  (4 `.so`, 4 `.receipt.json`, 4 `.vectors.json`, 4 IDL `.json`) is byte-identical.
  Hash manifests: [`boopy253/build-hashes-run1.txt`](boopy253/build-hashes-run1.txt) and
  [`boopy253/build-hashes-run2.txt`](boopy253/build-hashes-run2.txt).

### Deterministic ELF hashes

| Example | ELF bytes | SHA-256 (run 1 = run 2) | `elfSha256` in vector file |
| --- | ---: | --- | --- |
| `counter` | 1,696 | `12e06fcb5567ac18137a16573ce0ce44b1cffba0f4252ec728e2ce3d83563a47` | match |
| `ledger` | 3,952 | `71421645011707ee9caaebbb245d23a81eb9cbb1786adfbdcafac863a93d1a4f` | match |
| `pool` | 2,480 | `fcf89da564c7bc0d745b592f099afae93548f81b3cc0eabe17b1dea856c9e6b2` | match |
| `vault` | 3,352 | `b1fc7b76521ebb4ba0e1557612ac82b96c751d3d7a8f0752f4d620bbbbd3a5be` | match |

Cross-check output: [`boopy253/vector-elf-hashes.txt`](boopy253/vector-elf-hashes.txt).

### LiteSVM replay counts

| Example | Vectors | Accepted | Rejected as expected | Excluded by runtime | Mismatched |
| --- | ---: | ---: | ---: | ---: | ---: |
| `counter` (`initialize`, `increment`) | 260 | 80 | 180 | 0 | 0 |
| `ledger` (`create_mint`, `open_holding`, `mint_to`, `transfer`) | 570 | 160 | 410 | 0 | 0 |
| `pool` (`create`, `swap_x_for_y`) | 310 | 80 | 230 | 0 | 0 |
| `vault` (`open`, `record_deposit`, `shut`, `withdraw`) | 560 | 160 | 400 | 0 | 0 |
| **Total** | **1,700** | **480** | **1,220** | **0** | **0** |
| `fixtures/increment.json` | 12 | — | — | — | 12/12 agree |

These are observations from LiteSVM 0.18.2 on the generated synthetic inputs, not a proof and not a
benchmark against another toolchain.

## leanchecker audit

`CrustSVM.check_sound` is defined in `CrustSVM/Pipeline.lean`; `CrustSVM.verified_on_chain` in
`CrustSVM/Spec.lean`. Each module was replayed from `.olean`s with Lean 4.36.0's `leanchecker` in
both `--fresh` and `--paranoid --fresh` modes:

| Command | Exit | Wall time | Output |
| --- | ---: | ---: | --- |
| `lake env leanchecker --fresh CrustSVM.Pipeline` | 0 | 150.51 s | empty (silent success) |
| `lake env leanchecker --paranoid --fresh CrustSVM.Pipeline` | 0 | 135.56 s | empty (silent success) |
| `lake env leanchecker --fresh CrustSVM.Spec` | 0 | 130.45 s | empty (silent success) |
| `lake env leanchecker --paranoid --fresh CrustSVM.Spec` | 0 | 125.83 s | empty (silent success) |

Logs: [`leanchecker-fresh-Pipeline.log`](boopy253/leanchecker-fresh-Pipeline.log),
[`leanchecker-paranoid-fresh-Pipeline.log`](boopy253/leanchecker-paranoid-fresh-Pipeline.log),
[`leanchecker-fresh-Spec.log`](boopy253/leanchecker-fresh-Spec.log),
[`leanchecker-paranoid-fresh-Spec.log`](boopy253/leanchecker-paranoid-fresh-Spec.log).

`lake env lean /tmp/print-axioms.lean` (file kept in `boopy253/print-axioms.lean`) printed exactly:

```text
'CrustSVM.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrustSVM.verified_on_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Log: [`boopy253/print-axioms.log`](boopy253/print-axioms.log). The `lake build` also runs
`CrustSVM/Audit.lean`, whose `#guard_msgs` assertions fail the build if either theorem gains an
axiom beyond those three.

## Negative controls

Logged in [`boopy253/negative-controls.log`](boopy253/negative-controls.log):

1. **Mutated ELF.** Flipping byte 848 of `build/counter.so` (`0x15` → `0x14`, SHA-256
   `8a6a2bbf…`) makes `crust-svm verify examples/counter.crust /tmp/counter-mutated.so` exit 1
   (`FAILED … is the image this compiler produces`) and makes the harness refuse the vectors with
   `these vectors were written for a different ELF` (exit 1).
2. **Swapped/strengthened specification clause.** Replacing
   `ensures exact: counter.count == old(counter.count) + by` with `… + by + 1` in a temporary
   source copy makes `crust-svm verify` exit 1 with `could not prove increment.exact` and
   `NOT verified: 3/4 obligations proved`.
3. `lake test` (part of `scripts/check.sh`) also reports
   `every one-bit ELF change rejected (1064 positions)`, `swapped artifact rejected` for three
   different artifacts, `proof about another program rejected`, and `sorry rejected` (run 1 log
   lines 34–48).

## Scope and honest limits

- **Platform covered:** native macOS 27.2.1 arm64 (Apple Silicon M5). Linux and Windows were not
  run here.
- **Toolchain note:** Lean was the `lean-toolchain`-requested 4.36.0 from the local mise install
  (not elan). Run 1's environment had `RUSTUP_TOOLCHAIN=stable` overriding
  `harness/rust-toolchain.toml`, so it used rustc 1.100.1; the clean rebuild (run 2) used the
  harness-pinned Rust 1.97.1. Build outputs matched byte-for-byte across both.
- **What the proof audit does and does not mean:** `leanchecker` replays the compiled module
  declarations in a fresh environment and their axiom sets were printed; this checks the Lean
  kernel side of the two named theorems. It does not audit the unverified parser/elaborator, the
  runtime/ELF loader, the Solana runtime, or any human-level design question.
- **Replay is not a proof; proofs say nothing about compute units or deployment.** The 1,700
  vectors and 12 increment cases are sampled runtime observations against synthetic inputs. The
  proofs cover all admissible inputs for the modelled source semantics, not compute-unit limits,
  rent, transaction size, concurrency, client behaviour, or what is deployed at any address.
- All checks ran locally with no network RPC, wallet, key or deployment; the only network use was
  fetching the pinned git dependencies declared in `lake-manifest.json` / crates from
  `harness/Cargo.lock`.

## AI disclosure

This work was performed by an AI assistant (Grok) operating the account owner's machine under
their direction. Every command above was executed locally; the numbers, hashes and logs in
`boopy253/` are from those runs. The PR commit is signed off with `git commit -s` and a
`Signed-off-by` line.
