# Crust-SVM

A native compiler and verification toolchain for Solana programs. You write a `.crust` file with its
specification next to the code. Crust-SVM proves the specification, compiles straight to an sBPF v3
ELF (no Rust, no LLVM), and checks that the bytes it wrote do what the source says.

**Research software, unaudited. Do not put funds behind it.**

```rust
program counter {
  error { Unauthorized }

  state Counter {
    authority: pubkey,
    count: u64,
  }

  instruction increment(by: u64)
    accounts { mut counter: Counter, authority: Signer }
    ensures only_authority: counter.authority == authority.key
    ensures exact: counter.count == old(counter.count) + by
  {
    require counter.authority == authority.key else Unauthorized;
    counter.count += by;
  }
}
```

Owner, discriminator, size, signer and writable checks are generated from the account types. Every
`Signer` also gets a proof obligation, here `authority_signed`, so a missing signature check fails
the proof. Arithmetic traps on overflow. Instruction and account discriminators, error codes and the
IDL follow Anchor's conventions.

## Quick start

You need [elan](https://github.com/leanprover/elan) (it installs the pinned Lean) and, for the SVM
replay only, [rustup](https://rustup.rs). The first build compiles the Lean proofs and takes a while.

```sh
git clone https://github.com/Solizardking/crust-svm && cd crust-svm
lake build
alias crust-svm="$PWD/.lake/build/bin/crust-svm"

crust-svm new hello                               # hello.crust from a template
crust-svm prove hello.crust                       # prove every `ensures`
crust-svm build hello.crust                       # build/hello.so, IDL, receipt
crust-svm test hello.crust                        # look for counterexamples, write vectors
crust-svm verify hello.crust build/hello.so       # prove, rebuild, compare byte for byte
```

Replay the vectors against the real ELF in LiteSVM:

```sh
(cd harness && cargo build --locked)
harness/target/debug/crust-svm-harness replay build/hello.so build/hello.vectors.json
```

`scripts/check.sh` does all of this for every example, and is what CI runs.

## What is proved

Two theorems carry the weight, and the build fails if either one uses an axiom beyond Lean's
standard three (`propext`, `Classical.choice`, `Quot.sound`):

- [`check_sound`](CrustSVM/Pipeline.lean): if the checker accepts an artifact, the ELF is exactly the
  image of its instruction stream, and on every admissible input that machine code halts with the
  exit code and account memory the source semantics prescribe.
- [`verified_on_chain`](CrustSVM/Spec.lean): if, in addition, the specification was proved, then
  whenever the machine code reports success, the account memory it leaves satisfies every `ensures`
  of the instruction that ran, given that the invariants held before.

The optimizer, register allocator and ELF writer are not trusted: their output is validated on
every build, and the build fails if validation does.

## What is not

- The parser and elaborator are ordinary code. The theorems start from the elaborated program;
  `crust-svm core file.crust` prints it so you can read what was actually proved.
- The checker runs as compiled Lean, so the Lean compiler is trusted along with its kernel. The
  machine model and runtime input layout, the ELF loader and the validator client are trusted too.
- The machine model has flat memory without access faults.
- Compute units and rent are not modelled. A program can be correct and still run out of budget.
- A specification only says what you wrote. Crust-SVM cannot tell you that you forgot a clause.
- Proof files are Lean code and run on your machine. Read one before running it.

[docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) has the full list of assumptions, and
[docs/AUDIT.md](docs/AUDIT.md) is the guide for reviewers, with the known gaps.

## Examples

| Program | Obligations proved | ELF bytes | Build | Vectors replayed | CU of accepted cases |
|---|---|---|---|---|---|
| [counter](examples/counter.crust) | 6 of 6 | 1,696 | 2 s | 260 | 72–87 |
| [vault](examples/vault.crust): time-locked SOL | 16 of 16 | 3,352 | 20 s | 560 | 67–142 |
| [ledger](examples/ledger.crust): capped token ledger | 16 of 16 | 3,952 | 23 s | 570 | 77–154 |
| [pool](examples/pool.crust): constant-product swap | 9 of 9, one by hand | 2,480 | 7 s | 310 | 89–157 |

Every replayed vector gave the exit code and account bytes the source semantics predicted. These are
local LiteSVM 0.18.2 observations on synthetic inputs from one 4-core machine, not a benchmark
against another compiler.

[Inventory](examples/inventory.crust) tracks available, held and shipped units for one SKU per
stock account. Receive 12, reserve 7, ship 3, then cancel. The order releases its remaining 4,
leaving 9 available, 0 held and 3 shipped. The specifications cover operator authorization, the
link between each reservation and its stock account, and the exact changes to both records.
Proving that the sum of all outstanding reservations equals the held count would require a
global invariant across accounts.

When automation cannot prove a clause, `prove` prints the goal with source names. Prove it in
`<file>.proof.lean` and the tool picks it up; [pool.proof.lean](examples/pool.proof.lean) does this
for the claim that the product of the reserves never shrinks.

## Not supported yet

Cross-program calls, PDAs, `u128`, signed integers, variable-length accounts, duplicate accounts,
more than 16 accounts, and instructions complex enough to need stack spills. The compiler rejects
these instead of guessing. `init` initialises an account the client has already created and assigned
to the program.

[docs/LANGUAGE.md](docs/LANGUAGE.md) is the language reference.

## Relation to Lean-SVM and Crust

[Lean-SVM](https://github.com/aeyakovenko/lean-svm) compiles Lean programs to sBPF with machine-level
proofs. Crust-SVM uses it as a library for the machine model, SSA backend, validators and ELF writer,
through the pinned [Solizardking fork](https://github.com/Solizardking/lean-svm). The language,
source semantics, lowering and its correctness proof, specification logic, proof automation, tester
and CLI are written here. No code from the [Crust compiler](https://github.com/Solizardking/Crust)
is included, and its `.crust` files are not compatible with this dialect.

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
