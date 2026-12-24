# Audit guide

For researchers reviewing Crust-SVM. It says what is claimed, what the claim rests on, where a bug
could hide, what we already know is missing, and how to reproduce every result.

Review the current `main` branch, and quote the commit you reviewed. One review is complete:
[crust-svm-2](../evidence/audit/crust-svm-2-devtino2605.md) by `devtino2605` covered `Core.lean` and
the frontend at `227bdf9`, and fixed five frontend bugs. Later frontend changes, including signature
clauses, and the other areas below have not been independently reviewed. Read that report first so
you don't repeat it. The known gaps combine it with the authors' own pass; they are a starting point,
not the full list.

## The claim

If `crust-svm verify file.crust file.so` succeeds, then for every admissible input, whenever the code
in `file.so` returns success, the final account memory satisfies every `ensures` clause and
re-establishes every invariant of the instruction that ran, assuming the invariants held before.

The formal statement is `verified_on_chain` in [Spec.lean](../CrustSVM/Spec.lean). It combines:

| Theorem | File | Says |
|---|---|---|
| `lowerProgram_correct` | `LowerCorrect.lean` | lowering preserves the meaning of any well-formed Core program |
| `check_sound` | `Pipeline.lean` | an accepted ELF behaves as `Program.run` says |
| `obligation_of_wp` | `Wp.lean` | the proof conditions imply the specification |

Read the statements and definitions first. The proofs are checked by Lean's kernel; what Lean cannot
check is whether the statements mean what we say they mean.

## Where a bug would matter most

In priority order. The first four are not covered by any proof.

### 1. Frontend: `CrustSVM/Frontend/Elab.lean` (770 lines), `Syntax.lean` (501 lines)

It turns source into Core and also builds the specification. A mistake here is compiled and "proved"
consistently, and nothing downstream will object.

- `accountChecks`: is every owner, discriminator, size, signer and writable check emitted for each
  account kind, in a safe order?
- `elabExpr` and `elabSpec` are separate translations of the same syntax. Can one expression mean
  something different in code and in a clause? Consider shadowing, booleans, division and constants.
- `elabInstr`: are invariants assumed only where that is justified, and required everywhere they must
  be re-proved?
- `writeCell`, `atomize`, `captured`, `select`: evaluation order, reused variable slots, and pubkeys
  copied word by word.
- `fieldOffset` and `stateBytes`: code, specification, IDL and tester must agree on the layout.
- Operator precedence and literal handling in the parser.

### 2. Core semantics and input layout: `CrustSVM/Core.lean` (291 lines)

`Program.run` is the definition of correct. Compare `walkStep`, `accSize`, `stride` and
`State.ofMem` with the serializer in the validator you target.

- Alignment, realloc padding, the duplicate marker, and the position of instruction data and program ID.
- Account count, data length and instruction length at their limits.
- Whether each cell a program can read lies inside memory the VM maps (see G2).

### 3. Specification semantics: `CrustSVM/Spec.lean` (190 lines)

- `Term.val`, `Fml.holds`, `Obligation` and the use of `assumes` in `verified_on_chain`.
- The argument that invariants hold on chain is informal. It needs every writer of the account to be a
  verified instruction of this program, and it needs the runtime rule that an account's owner can
  change only while its data is all zero. An upgrade or a second program version breaks it.

### 4. The prover command: `CrustSVM/Command.lean`, `CrustSVM/Prover.lean`

- Can a proof file make `prove` report success for something it did not prove? It runs in-process and
  can execute arbitrary Lean. Checks: `verified` exists, has the expected type, is about the program
  and specs just compiled, and uses only allowed axioms.
- Hostile proof files are a known weakness (G6). A bypass using ordinary-looking Lean is a finding.

### 5. The artifact checker: `CrustSVM/Pipeline.lean`

`check_sound` is proved, so review its hypotheses (`InputOk`, `PtrOk`) and its conclusion (`FinalMem`,
`CertifiedImage`, `MachineHalts`). `check` runs as compiled Lean, not in the kernel.

### 6. lean-svm

The sBPF machine model, assembler, ELF writer and validators come from
[the pinned fork](https://github.com/Solizardking/lean-svm) at `33f257ee`. Whether its model matches
the real VM is a trust assumption. The files that matter are `Compiler/ProgramMachine.lean`,
`Compiler/LowerObservation.lean`, `Compiler/CertifiedElf.lean` and `SBPF/ISA.lean`.

## Known gaps

We know about these. Showing that one is exploitable in a way we did not describe is still useful.

**G1. An `Account` clause does not imply a signature.** This was worse: until the change that added
`is_signer` to clauses, specifications could not mention signatures at all. Now each `Signer` gets an
obligation named `<account>_signed`, stated separately from the code that emits the check, and
clauses can use `account.is_signer`. A clause about an `Account` still says only what it says. This
one is proved although nobody has to sign:

```rust
permissionless instruction go
  accounts { mut s: S, k: Account }          // Account, not Signer
  ensures only_k: s.k == k.key               // add `&& k.is_signer` and the proof fails
{ require s.k == k.key else E; s.a = 1; }
```

There is no lint for it, because comparing the key of an unsigned account is also how a program
checks a payout address. Look for a `_signed` obligation wherever a clause name suggests authority.

**G2. The theorem's memory never faults.** lean-svm's `ProgramMachine` has one flat address space. An
out-of-region access, which the real VM rejects, is not ruled out by `check_sound`. We rely on Core
reading only headers and size-checked account data, and on replay. lean-svm has a machine with faults
and compute metering (`SBPF/V3Machine.lean`); Crust-SVM is not connected to it.

**G3. Unmentioned changes are not reported.** If a clause says nothing about a field, the instruction
may change it. Replacing the stored authority does not break a clause about the balance, and there is
no warning.

**G4. Clauses hold on success only.** An instruction that always fails satisfies `ensures 1 == 2`.
`prove` accepts it; `test` warns when no generated input succeeds.

**G5. The specification language has sharp edges.**
- Numbers are unbounded integers. `x / 0` is `0` in a clause, though it fails in code.
- A `let` that shadows an argument does not affect clauses, which still refer to the argument.
- `for i in 5..2` runs zero times without a warning.

**G6. Proof files are not sandboxed.** They are Lean programs running with your permissions. Use a
throwaway machine for files you did not write.

**G7. `init` is not atomic with account creation.** It accepts any zeroed account of the right size
owned by the program. If a client creates and initialises in separate transactions, someone else can
initialise it first.

**G8. Not modelled:** compute units, rent, transaction size, account locks, and the validator's loader
and feature set. Replay uses LiteSVM 0.18.2 with its default features, which may differ from a live
cluster. The harness also turns signature verification off and sets the signer flags directly.

**G9. The tester is not independent of the frontend.** Expected results come from the same elaborated
program, so replay can expose a wrong compiler or runtime model, but not a mis-parsed source file.

**G10. Open items from the crust-svm-2 review**, described in its section 5:
- The `Clock` check compares the key but not the data length, and `unix_timestamp` is signed in
  Solana but unsigned here.
- With a hand-written proof file, a per-clause line can say `proved` for a theorem of the wrong type.
  The final verdict is still `NOT verified`, and the exit code is non-zero.
- No lint fires for a second `Signer` that is never used.
- Lamports can be moved back into an account after `close` in the same instruction, which leaves it
  alive but unusable.

## Reproduce the results

You need elan, rustup and about 11 minutes for a clean build on 4 cores. No wallet, key or network
endpoint is used after dependencies are fetched.

```sh
git clone https://github.com/Solizardking/crust-svm && cd crust-svm
git checkout <commit under review>
scripts/check.sh                                    # everything below, for all examples
```

| Command | Expected |
|---|---|
| `lake build` | succeeds; `Audit.lean` fails it if a main theorem gains an axiom |
| `lake test` | `all tests passed` |
| `crust-svm prove examples/vault.crust` | 16/16; counter 6/6, ledger 16/16, pool 9/9 |
| `crust-svm verify examples/counter.crust build/counter.so` | `verification succeeded` |
| `crust-svm-harness replay build/x.so build/x.vectors.json` | `0 mismatched` for each instruction |
| `crust-svm-harness increment build/counter.so fixtures/increment.json` | `12/12 cases agree` |

SHA-256 of the example ELFs, unchanged since `227bdf9`:

```text
12e06fcb5567ac18137a16573ce0ce44b1cffba0f4252ec728e2ce3d83563a47  counter.so
71421645011707ee9caaebbb245d23a81eb9cbb1786adfbdcafac863a93d1a4f  ledger.so
fcf89da564c7bc0d745b592f099afae93548f81b3cc0eabe17b1dea856c9e6b2  pool.so
b1fc7b76521ebb4ba0e1557612ac82b96c751d3d7a8f0752f4d620bbbbd3a5be  vault.so
```

The crust-svm-2 reviewer reports the same four hashes from their own build. GitHub Actions has not
completed a run on this repository yet.

### Useful while reviewing

```sh
crust-svm core file.crust                           # the program the theorems are about
crust-svm asm file.crust                            # the instructions in the ELF
crust-svm test file.crust --cases 20000 --seed 7    # more inputs, different seed
```

Print a theorem and its axioms from the repository root:

```sh
cat > /tmp/review.lean <<'EOF'
import CrustSVM
#check @CrustSVM.verified_on_chain
#print axioms CrustSVM.verified_on_chain
EOF
lake env lean /tmp/review.lean                      # propext, Classical.choice, Quot.sound
```

## Suggested attacks

1. Find a `.crust` file whose `core` output does not match its source.
2. Find a clause that is proved but false of the running program, other than through G1 to G5.
3. Reach a state where an assumed invariant is false: revival after `close`, `init` races, two state
   types that can be confused, crafted instruction data.
4. Craft an account list or instruction data where LiteSVM and `Program.run` disagree. Fuzz the
   harness inputs directly instead of using the bundled generator.
5. Make the compiled program touch unmapped memory.
6. Get `check` to accept an ELF that `build` did not produce and that behaves differently.
7. Get `prove` to report `verified` for a false clause.
8. Write a program that compiles for an unsupported feature it should have rejected.

## Severity

| Level | Meaning |
|---|---|
| Critical | `verify` succeeds and the program violates a clause on a real runtime |
| High | a generated account check is missing or wrong, or Core differs from the runtime's input layout |
| Medium | source and specification disagree in a way a careful author would miss; a documented assumption is false |
| Low | rejects a valid program, misleading output, missing lint, wrong documentation |

## Reporting

Include the commit, the `.crust` file, the commands and their output, the expected behaviour, and
which theorem or assumption fails, if any. Agree on a private channel with the maintainers for
Critical and High findings before opening a public issue. Never test against other people's deployed
programs or funds; everything here runs locally.
