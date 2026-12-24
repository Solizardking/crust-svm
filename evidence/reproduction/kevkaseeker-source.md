# crust-svm-1: reproduction on native Windows 11 and WSL (Linux)

Contributor: @kevkaseeker-source. Slot `crust-svm-1` ([#3](https://github.com/Solizardking/crust-svm/issues/3)).
Done before activation; nothing is owed unless the slot is activated.

Baseline: `227bdf925efd327585ab422a1485e68c552bdb52` (PR #2 merged), fresh `git clone` from
`Solizardking/crust-svm`. Logs are in [`kevkaseeker-source/`](kevkaseeker-source/) with cargo/lake
download and compile lines removed.

## Result

Both platforms pass `scripts/check.sh` end to end, and every file in `build/` is byte-identical
between native Windows and WSL: the four ELFs, their IDLs, receipts and vector files.

| | Native Windows 11 | WSL 2 (Linux) |
|---|---|---|
| OS | Windows 11 Home, build 26300 | Ubuntu on WSL 2, kernel 6.6.87.2-microsoft-standard-WSL2 |
| CPU | AMD Ryzen 5 5600X, 6 cores / 12 threads | same machine |
| Lean | 4.36.0 `x86_64-w64-windows-gnu`, commit 611c117b | 4.36.0 `x86_64-unknown-linux-gnu`, commit 611c117b |
| Rust | 1.97.1 (8bab26f4f), cargo 1.97.1, MSVC host | 1.97.1 (8bab26f4f) |
| LiteSVM | 0.18.2 (`harness/Cargo.lock`) | 0.18.2 |
| Shell | Git Bash, git 2.53.0.windows.2 | bash |
| `scripts/check.sh` exit | 0 | 0 |
| Wall time, cold (deps fetched, harness compiled) | 940 s to the failure below; 269 s for the passing rerun (Lean deps and harness cached) | 857 s |
| Wall time, clean `build/` + `.lake/build` | 281 s (packages and harness cached) | n/a |

The Windows wall times overlap other local builds and are only a rough guide.

## ELF SHA-256 (step 2)

| Example | Windows run 2 | Windows clean rebuild | WSL |
|---|---|---|---|
| counter | `12e06fcb5567ac18137a16573ce0ce44b1cffba0f4252ec728e2ce3d83563a47` | same | same |
| ledger | `71421645011707ee9caaebbb245d23a81eb9cbb1786adfbdcafac863a93d1a4f` | same | same |
| pool | `fcf89da564c7bc0d745b592f099afae93548f81b3cc0eabe17b1dea856c9e6b2` | same | same |
| vault | `b1fc7b76521ebb4ba0e1557612ac82b96c751d3d7a8f0752f4d620bbbbd3a5be` | same | same |

The clean rebuild deleted `build/` and `.lake/build` (not `.lake/packages`) and reran
`scripts/check.sh`. Each `build/<name>.vectors.json` records `elfSha256`, and it equals the file
hash of `build/<name>.so` on both platforms. The repository commits no reference hashes, so there
is nothing upstream to compare against beyond that.

## Replay (step 3)

| Example | Vectors | Mismatched |
|---|---:|---:|
| counter | 260 | 0 |
| ledger | 570 | 0 |
| pool | 310 | 0 |
| vault | 560 | 0 |
| **total** | **1,700** | **0** |

0 excluded by the runtime on every instruction. `harness increment`: 12/12 cases agree.
Identical on both platforms. `lake test`: 47/47 `ok`.

## Kernel check (step 4)

`lake env lean print-axioms.lean` (Windows):

```
'CrustSVM.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CrustSVM.verified_on_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env leanchecker --fresh CrustSVM.Pipeline` (contains `check_sound`): exit 0, 274 s.
`lake env leanchecker --fresh CrustSVM.Spec` (contains `verified_on_chain`): exit 0, 272 s.
`lake env leanchecker-paranoid --fresh` on the same two modules: exit 0, 318 s and 322 s.
All four checkers print nothing on success; the logs are empty and the exit codes are the result.
These ran on Windows only, with the `leanchecker` binaries shipped in the Lean 4.36.0 toolchain.

## Windows findings

1. **`crust-svm.exe` cannot start from `scripts/check.sh` on a stock Windows setup.** The first
   run passed `lake build` and all 47 tests, then stopped at the first example with exit 127:
   `error while loading shared libraries: libleanshared.dll` ([`win-run1.log`](kevkaseeker-source/win-run1.log)).
   `supportInterpreter = true` links the executable against the toolchain's shared libraries,
   and elan does not put `~/.elan/toolchains/<ver>/bin` on `PATH`. Adding that directory to
   `PATH` fixes it, and that is how every passing Windows run here was made. `lake env bash
   scripts/check.sh` is not a workaround: on Windows it starts `C:\Windows\System32\bash.exe`,
   which is WSL, not Git Bash.
2. **CRLF checkout.** Git for Windows defaults to `core.autocrlf=true` system-wide and the repo
   has no `.gitattributes`, so a default clone checks every text file out with CRLF. The main
   runs used `git clone -c core.autocrlf=false`. A separate default (CRLF) clone also passes
   `scripts/check.sh` (Git Bash tolerates the CRLF script), and its ELFs and vector files match
   the hashes above. Only the receipts differ: `source.sha256` hashes the CRLF source bytes,
   for example counter `395e9ae2…` instead of `59686f60…`
   ([`win-crlf.log`](kevkaseeker-source/win-crlf.log)). A `.gitattributes` with
   `* text=auto eol=lf` would make default Windows clones produce the same receipts.

## Limits

- A replay is not a proof, and the proofs say nothing about compute units or about any deployed
  program. No deployment, RPC or key was involved.
- macOS was not tested. Windows and WSL ran on the same machine.
- `leanchecker` re-checks what the `.olean` files contain. It does not review whether the
  theorem statements say what their names claim, and it does not cover the parser and
  elaborator, which the proofs do not reach (see crust-svm-2).

## Commands

```
git -c core.autocrlf=false clone https://github.com/Solizardking/crust-svm.git
git checkout 227bdf925efd327585ab422a1485e68c552bdb52
# Windows only: export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
bash scripts/check.sh
sha256sum build/*.so
rm -rf build .lake/build && bash scripts/check.sh && sha256sum build/*.so
lake env lean evidence/reproduction/kevkaseeker-source/print-axioms.lean
lake env leanchecker --fresh CrustSVM.Pipeline
lake env leanchecker --fresh CrustSVM.Spec
```

AI disclosure: Claude (Anthropic) ran the commands and drafted this report; Grok listed expected
Windows problems in advance (one of them, that CRLF breaks `check.sh`, turned out wrong).
Every number above comes from the logs in this folder.
