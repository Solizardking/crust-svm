# Architecture

```text
 file.crust
    │  parse, type-check, insert account checks          Frontend/      not verified, tested
    ▼
 Core program + specification                            Core, Spec
    │                         └── weakest preconditions ──► Lean proof   Wp, Command     kernel-checked
    │  lowering                                          Lower          proved once, for all programs
    ▼
 lean-svm source language → SSA                          lean-svm       proved once, for all programs
    │  optimize, allocate registers, encode              lean-svm       untrusted, output validated
    ▼
 ELF bytes                                               Pipeline      `check`, proved sound
    │
    └── replay in LiteSVM                                harness/       observation, no proof
```

| Module | Role |
|---|---|
| `Core` | The verified source language and its semantics, `Program.run` |
| `Lower`, `Exec`, `ExprCorrect`, `LowerCorrect` | Translation to lean-svm's source language and `lowerProgram_correct` |
| `Pipeline` | `build`, the artifact checker, and `check_sound` |
| `Spec` | Meaning of `ensures` and invariants; `verified_on_chain` |
| `Wp` | Weakest preconditions, proved sound, and the `crust_auto` tactic |
| `Frontend/Syntax`, `Frontend/Elab` | Parser, type checker, lints, generated account checks |
| `Command`, `Prover` | `crust_file` and `crust_verify` in Lean; running them from the CLI |
| `Tester`, `Idl` | Random inputs, counterexamples, replay vectors; IDL and Core printer |
| `Audit` | Fails the build if a trusted theorem gains an axiom |

## Semantics in brief

A Core program sees the runtime's serialized input as accounts made of 8-byte words. It walks the
accounts, dispatches on the first 8 bytes of instruction data, and runs one handler. Failure returns
an error code; the runtime then discards all changes. Specifications are stated over unbounded
integers, so a clause such as `a - b == c` never wraps.

Clauses are guaranteed on success only. An invariant is assumed for every initialised state account
an instruction reads and proved again for every one it can write. It is therefore inductive: it holds
on chain as long as only this program, with every instruction verified, has written the account.

## Artifact checks

`build` returns an artifact only if all six pass, and `check_sound` needs exactly these:

1. `core-wellformed`: indices are in range, so the lowering theorem applies.
2. `target-wellformed`: the lowered program is in the proved subset.
3. `optimizer-certificate`: each optimization step is validated against the SSA before it.
4. `spill-free`: no stack slots, which discharges lean-svm's stack-privacy premise.
5. `machine-refinement`: the allocated machine code refines the optimized SSA.
6. `elf-image`: the bytes are the exact image of that machine code.

The receipt records these results and SHA-256 digests of the source, the Core program and the ELF. It
lists the obligations without claiming them; `crust-svm verify` is the command that establishes them.

## Trusted base

- Lean's kernel, and its compiler and runtime, because `check` runs as native code.
- lean-svm's model of sBPF v3 and of `CertifiedImage`, and the input layout stated in `Core`.
- `InputOk`: a 4096-byte stack and an input pointer below 2^40. The runtime uses `0x400000000`.
- The frontend. A mis-parse would prove and compile the wrong program consistently. The mitigations
  are `crust-svm core`, the test suite, and replaying vectors.
- The Solana runtime: loading, serialization, committing account changes, and rolling back failures.
- `crust-svm prove` runs proof files in-process. It checks that the theorem is about the program just
  compiled and which axioms it uses, but it is not a sandbox against hostile Lean code. To check a
  proof independently, replay the compiled module with a tool such as `lean4checker`.

Not modelled: memory access faults (lean-svm's `ProgramMachine` uses one flat address space), compute units, rent, transaction size, concurrency, and anything a client does.

See [AUDIT.md](AUDIT.md) for the known gaps and how to review them.

## Known costs

Validating the optimizer's steps dominates build time and grows faster than linearly with program
size: about 2 s for the counter and 23 s for the four-instruction ledger.

## Next

1. Cross-program calls for system and token transfers, with a specified callee contract.
2. PDA derivation and signing.
3. Stack spills, by proving stack privacy instead of requiring that there are none.
4. Faster optimizer validation.
5. Independent review of `Core` and the frontend, which is where a mistake would hurt most.
