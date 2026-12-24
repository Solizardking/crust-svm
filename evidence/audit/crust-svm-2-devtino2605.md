# TCB Audit Report (`crust-svm-2`): `CrustSVM/Core.lean` & `CrustSVM/Frontend/Elab.lean`

- **Slot / Issue**: `crust-svm-2` ([`Solizardking/crust-svm#4`](https://github.com/Solizardking/crust-svm/issues/4))
- **Auditor**: `@devtino2605` (activated in [`#4 (comment)`](https://github.com/Solizardking/crust-svm/issues/4#issuecomment-8037015565))
- **Baseline Reviewed**: `227bdf925efd327585ab422a1485e68c552bdb52` (`lean-svm` pinned at `33f257ee05a39de431ef708ec07268dea71042e1`)
- **Toolchain Pins**:
  - Lean: `leanprover/lean4:v4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, `x86_64-w64-windows-gnu`)
  - Lake: `5.0.0-src+611c117`
  - Rust / Cargo: `1.100.1` (`20ddd0171 2026-11-25`)
  - Replay Runtime: `litesvm = "=0.18.2"` (`harness/Cargo.toml`, `--locked`)

---

## 1. Scope & Review Coverage

### Reviewed End-to-End
1. **`CrustSVM/Core.lean` (291 lines)**: Core expression/statement operational semantics (`ArithOp.eval`, `Expr.eval`, `Stmt.exec`), Solana loader v3 / ABI v1 input walk (`walkStep`, `walk`, `accSize`, `stride = 10336`, `maxDataLen = 10485760`, `maxAccounts = 16`), multi-handler slot indexing (`Program.slots`, `dispatch`, `Handler.run`, `Program.run`), and static well-formedness (`Expr.wf`, `Stmt.wf`, `Handler.wf`, `Program.wf`).
2. **`CrustSVM/Frontend/Syntax.lean` (501 lines)**: Lexer (`u64` decimal/hex literal parsing, `_` digit separators, `n < 2^64` bounds check, string literals), keyword reservation, operator precedence and associativity (`==>` right-associative, non-chainable comparisons), expression blocks, statements, and top-level declarations.
3. **`CrustSVM/Frontend/Elab.lean` (770 lines)**: Type checking, base58 address decoding, Anchor SHA-256 discriminators, `accountChecks` generation, `elabExpr` vs `elabSpec` semantic parity, `atomize` / `select` / `writeCell` hoisting and 4-word `pubkey` self-aliasing safety, constant folding, pure function inlining, state invariant assumptions vs proof obligations, and static lints.
4. **TCB Boundary Cross-Checks**: Statement-level inspection of `CrustSVM/Spec.lean` (`Term.val`, `Fml.holds`, `Obligation`, `verified_on_chain`), `CrustSVM/Wp.lean` (`wpV`, `wpB`, `wpS`), `CrustSVM/Pipeline.lean` (`Artifact.check`, `check_sound`), `CrustSVM/Admissible.lean` (`ordinary_admissible`), `CrustSVM/Command.lean`, `CrustSVM/Prover.lean`, `CrustSVM/Tester.lean`, and `docs/LANGUAGE.md`.

### Out of Scope (Not Reviewed Line-by-Line)
- Internal machine proofs and sBPF ISA semantics inside the external `lean-svm` package (`33f257ee`), beyond verifying `#print axioms CrustSVM.verified_on_chain` (`propext`, `Classical.choice`, `Quot.sound`).
- Proof scripts inside `CrustSVM/ExprCorrect.lean` and `CrustSVM/LowerCorrect.lean` (kernel-checked by `lake build` and `CrustSVM/Audit.lean`).
- `CrustSVM/Idl.lean` JSON serialization formatting and Solana cluster runtime differences outside `LiteSVM 0.18.2`.

---

## 2. Executive Summary

No Critical or High defects were found in `Core.lean` or `accountChecks`: all generated owner, size, discriminator, writable, signer, and `Clock` sysvar checks, as well as the serialized Solana input walk and multi-word `pubkey` stores, match `docs/LANGUAGE.md` and `LiteSVM 0.18.2`.

The audit identified **five reproducible elaborator bugs** in `CrustSVM/Frontend/Elab.lean` and `CrustSVM/Frontend/Syntax.lean` (Section 3), fixed all five without modifying `Core.lean` or any proof/lowering module, and wired an **adversarial TCB & regression test suite** (`126` assertions total, up from `47` at baseline) directly into `Tests.lean` (`lake test` and `scripts/check.sh`). All four example ELFs remain **byte-for-byte identical** to baseline `227bdf9`. Five non-bug design observations and open questions are separated in Section 5.

---

## 3. Confirmed Elaborator Bugs & Fixes

Every finding below was reproduced on clean baseline `227bdf9` alongside a baseline control showing the stricter rule already enforced elsewhere in the frontend.

### F1 (Medium) — Predefined Built-ins `U64_MAX` and `program_id` Can Be Redefined/Shadowed & `program_id` Is Missing from `elabSpec`
- **Location**: `CrustSVM/Frontend/Elab.lean:268-283, 525-531, 728-747`
- **Root Cause**: `docs/LANGUAGE.md` defines `U64_MAX` (*"`U64_MAX` is predefined"*) and `program_id` (*"`program_id` is the running program"*) as built-in values, yet:
  1. `elabSpec` (`L525-531`) handles `U64_MAX` (`L530`) but omits `program_id`, causing valid specifications such as `ensures s.owner == program_id` or `ensures s.k == program_id` to fail compilation with ``unknown name `program_id` in a specification`` even though `s.k = program_id;` compiles cleanly in the instruction body (`L281-282`).
  2. Neither `U64_MAX` nor `program_id` is reserved against redefinition or shadowing. Declaring `let U64_MAX = 0;` rebinds `U64_MAX` to `0` in `elabExpr` (`L269` `scope.lookup` runs before `L280`), while `elabSpec` still resolves `U64_MAX` to `2^64 - 1` (`L530`) — creating a silent code-vs-spec divergence. Worse, declaring `const U64_MAX: u64 = 0;` overrides `U64_MAX` in both code and `ensures` (`L529` `consts.lookup` runs before `L530`), causing `crust-svm prove` to report `verified: 1/1` for `ensures capped: s.a == U64_MAX` when `s.a` is `0`.
- **Minimal Reproducers (verified at `227bdf9`)**:
  ```rust
  // (a) Rejected at 227bdf9 (`error: unknown name `program_id` in a specification`):
  program p1 {
    state S { k: pubkey, }
    permissionless instruction go accounts { mut s: S }
      ensures s.k == program_id && s.owner == program_id
    { s.k = program_id; }
  }

  // (b) Accepted & proved (`verified: 1/1`) at 227bdf9 with `s.a = 0`:
  program p2 {
    const U64_MAX: u64 = 0;
    state S { a: u64, }
    permissionless instruction go accounts { mut s: S }
      ensures capped: s.a == U64_MAX
    { s.a = 0; }
  }

  // (c) Code/spec divergence accepted & proved (`verified: 1/1`) at 227bdf9:
  program p3 {
    state S { a: u64, }
    permissionless instruction go accounts { mut s: S }
      ensures lt_max: s.a < U64_MAX
    { let U64_MAX = 0; s.a = U64_MAX; }
  }
  ```
- **Baseline Control**: Built-in account kinds (`Signer`, `Account`, `Clock`), built-in account properties (`key`, `owner`, `lamports`, `is_signer`, `is_writable`), and built-in functions (`min`, `max`, `move_lamports`, `close`) are already explicitly protected in `Elab.lean:728-736`.
- **Fix**:
  1. Support `program_id` in `elabSpec` via `specCell true c.ctx.nAccs (2 + c.ctx.nArgs) .pubkey`, while rejecting `program_id` inside state `invariant` declarations (`if c.self.isSome`) where `c.ctx` has no instruction frame (`nAccs = 0`, `nArgs = 0`).
  2. Protect `builtinValues := ["U64_MAX", "program_id"]` against redefinition/shadowing across `const`, `state` fields, `fn` names/parameters, `instruction` accounts/arguments, `let` (statement and expression-block), and `for` loop variables.
- **Regression Tests**: `program_id in ensures proved end-to-end`, `program_id in state invariant rejected`, plus 10 shadowing rejection tests across all declaration and binding forms (`Tests.lean`).

### F2 (Low/Medium) — Expression-Block `let` Drops Type Annotations & Permits Account Shadowing (Along with `for` Loops)
- **Location**: `CrustSVM/Frontend/Syntax.lean:51, 330-334`; `CrustSVM/Frontend/Elab.lean:331-336, 455-460`
- **Root Cause**: `Syntax.block` parsed optional `: Ty` annotations via `if ← eatSym ":" then discard ty`, discarding the declared type instead of storing `Option Ty` in `SExpr.block`. In addition, statement `let` (`Elab.lean:410`) rejects shadowing an account name (`` `{n}` is already the name of an account ``), whereas expression-block `let` (`L333`) and `for v in lo..hi` (`L456`) omitted that check.
- **Minimal Reproducer (accepted with `rc = 0` by `crust-svm check --deny-warnings` at `227bdf9`)**:
  ```rust
  program p {
    state S { a: u64, }
    fn bad(x: u64) -> u64 { let y: bool = x + 1; 0 }
    permissionless instruction go(x: u64) accounts { mut s: S }
      ensures s.a >= 0
    {
      for s in 0..2 { s.a += bad(s); }
    }
  }
  ```
- **Baseline Control**: Statement `let y: bool = x + 1;` is rejected with `` `y` is declared bool, found u64 ``, and statement `let s = 0;` is rejected with `` `s` is already the name of an account ``.
- **Fix**: Preserve `Option Ty` in `SExpr.block`, check `t == v.ty` in `elabExpr`, and enforce the account-shadowing check on both expression-block `let` and `for` loop variables.
- **Regression Tests**: `block let type annotation mismatch`, `block let matching type annotation`, `block let shadows account`, `for variable shadows account` (`Tests.lean`).

### F3 (Low) — Invariants on Unused `state` Declarations Bypass Elaboration & Duplicate-Name Checks
- **Location**: `CrustSVM/Frontend/Elab.lean:686-696, 749-753`
- **Root Cause**: Top-level `elaborate` explicitly validates uncalled `fn` declarations (`L749-752`), but `StateDecl.invariants` were only elaborated inside `elabInstr` when an instruction declared an account of that `state`. Any `state` unused by instructions could carry malformed invariants (undeclared identifiers, non-formula integer terms, or duplicate invariant names) and still pass `crust-svm check --deny-warnings`, `build`, and `prove`.
- **Minimal Reproducer (accepted with `rc = 0` at `227bdf9`)**:
  ```rust
  program p {
    state Unused { x: u64, invariant bad: missing == 1, }
    state S { a: u64, }
    permissionless instruction go accounts { mut s: S }
      ensures s.a == 1
    { s.a = 1; }
  }
  ```
- **Baseline Control**: Declaring `u: Unused` in `go`'s accounts immediately rejects `missing` with ``unknown name `missing` in a specification``.
- **Fix**: Validate every `state`'s invariants and check `noDup "invariant name"` in top-level `elaborate`.
- **Regression Tests**: `unused state invariant unknown identifier`, `unused state invariant non-formula`, `unused state duplicate invariant name` (`Tests.lean`).

### F4 (Low) — Flat `St.used` List Causes False-Negative Unused-Argument & Unused-Account Lints
- **Location**: `CrustSVM/Frontend/Elab.lean:199-200, 269-275, 356-360, 632-639, 707-713`
- **Root Cause**: `St.used` recorded bare identifier strings across all namespaces:
  1. Inlining `fn inc(x: u64) -> u64 { x + 1 }` ran `elabExpr fn.body` against the caller's `St`, so reading parameter `x` inside `inc` called `markUsed "x"` and silenced `argument 'x' is never used` on an unused caller instruction argument `x`.
  2. Shadowing an unread argument via `let x = 1; s.a = x;` or `for x in 0..2 { s.a += x; }` marked `"x"` as used when reading the local binding.
  3. `mentionsName` (`L632-639`) matched bare `.name _ m` in `ensures`, where bare names can only denote constants or arguments (accounts in `ensures` must appear as `acc.field`), so `const c: u64 = 7;` + `ensures s.a == c` silenced `account 'c' is never used` on an unused `c: Account`.
- **Minimal Reproducer (accepted with `0` warnings under `--deny-warnings` at `227bdf9`)**:
  ```rust
  program p {
    state S { a: u64, }
    fn inc(x: u64) -> u64 { x + 1 }
    permissionless instruction go(x: u64) accounts { mut s: S }
      ensures s.a == 2
    { s.a = inc(1); }
  }
  ```
- **Fix**: Namespace `St.used` entries (`acc {n}`, `arg {s}`, `{a}.key`, `error {n}`), omit `markUsed` on local/parameter `scope.lookup`, and replace `mentionsName` with `mentionsAcc` matching account field projections `.field _ (.name _ m) _`.
- **Regression Tests**: 6 positive/negative lint tests covering `let` shadowing, `let x = x + 1`, `for` shadowing, inlined `fn` parameter collision, and `const`-vs-`account` in `ensures` (`Tests.lean`).

### F5 (Low) — Misleading Wrong-Arity Diagnostics on Built-in `min`, `max`, and Specification `old` (Plus `const` Hoisted-Pre Guard)
- **Location**: `CrustSVM/Frontend/Elab.lean:340-347, 538-541, 740-746`
- **Root Cause**: `elabExpr` matched only `.call p "min" [a, b]` / `.call p "max" [a, b]`, falling through to user function lookup and reporting ``unknown function `min` `` on `min(1, 2, 3)` despite reserving `min` as a built-in at `L735`. Similarly, `elabSpec` matched only `.call p "old" [e]`, falling through on `old(s.a, s.a)` to `` `old` cannot be used in a specification; write the formula out`` (contradicting `L339` `` `old(...)` is only available in `ensures` ``). In addition, `const` elaboration (`L740`) discarded `st.pre` via `(v, _)`; requiring `st.pre.isEmpty` guarantees no future constant-folding path can leave hoisted runtime statements unexecuted.
- **Fix**: Add explicit arity-mismatch branches for `min`, `max`, and `old`, and require `st.pre.isEmpty` on `const` evaluation.
- **Regression Tests**: `min wrong arity reports argument count`, `max wrong arity reports argument count`, `old wrong arity reports argument count` (`Tests.lean`).

---

## 4. Claim-vs-Code Verification Matrix (`Core.lean`, `Syntax.lean`, `Elab.lean`)

| Area | Rule / Invariant (`docs/LANGUAGE.md` & Solana ABI) | Verified Location | Status & Test Coverage |
|---|---|---|---|
| Lexer `u64` bounds | Decimal & `0x` hex with `_`; reject `n >= 2^64`; no unary minus | `Syntax.lean:165-178, 286` | **Sound** — tested at `0xffff_ffff_ffff_ffff` and `2^64` |
| Precedence & comparisons | `* / %` > `+ -` > cmp (non-chainable) > `&&` > `\|\|` > `==>` (right-assoc) | `Syntax.lean:252-281` | **Sound** — chained cmp & precedence tested |
| Base58 `pubkey` literals | Exact 32-byte decode + leading `'1'` zero-byte count match | `Elab.lean:47-56` | **Sound** — invalid alphabet & length rejected |
| Error codes | Anchor built-ins `3000,3002,3003,3006,3007,3010,3015`; user errors `6000 + i`; nonzero in `Stmt.wf` | `Elab.lean:19-27, 750`; `Core.lean:277` | **Sound** — all 7 Anchor codes + `6000+i` tested |
| Discriminators | `le64 (sha256("global:" ++ instr)[0..8])` and `le64 (sha256("account:" ++ State)[0..8])` | `Elab.lean:43-45, 610, 687` | **Sound** — verified across replay & ABI tests |
| Entry walk & limits | `n <= slots <= 16`; non-dup marker `0xff` (`errDup`); `data_len <= 10 MiB` (`errData`); `stride = 10336`; 8-byte alignment | `Core.lean:84-90, 195-214, 252-258` | **Sound** — `errKeys`, `errDup`, `errData` (`10 MiB + 1`), `errIx` tested |
| Multi-handler `ix` cursor | `Program.run` passes `ix = bases p.slots`; for `h.nAccs < p.slots`, `walkStep` preserves `cur` for `i >= n`, so `bases h.nAccs == bases p.slots` | `Core.lean:198-214, 235, 257`; `Elab.lean:276, 282` | **Sound** — verified in multi-handler `abi` test (`slots=4`, `hInit.nAccs=1`) |
| `accountChecks` (`State`, `init`, `Signer`, `Clock`, `Account`) | `mut` -> flag byte 2 (`3006`); `Signer` -> flag byte 1 (`3010`); `Clock` -> `SysvarC1ock...` (`3015`), read-only; `State` -> `owner == program_id` (`3007`), `len == 8 + 8*words` (`3003`), `init` requires `disc == 0` (`3000`), writes `stateDisc`, zeroes all field words; normal requires `disc == stateDisc` (`3002`) | `Elab.lean:615-631, 667-671`; `Syntax.lean:445` | **Sound** — every failure code, `init` dirty-field zeroing, and `Clock` offsets (`11, 13, 15`) tested |
| `close(src, dst)` & `move_lamports` | Source must be program-owned `mut` `State`; dst must be `mut` and `src != dst`; checked lamport subtraction/addition; `close` writes `closedDisc = 0xffff_ffff_ffff_ffff` | `Elab.lean:395-402, 466-483` | **Sound** — tested same-tx re-init (`3000`) & post-close use (`3002`) |
| `bool` representation | Wire args checked `<= 1` (`errIx`); account cells normalized via `!= 0`; specs use `!= 0` | `Elab.lean:189, 277, 507, 682-683` | **Sound** — wire `2` rejected (`errIx`), cell `42` read as `true` |
| Checked `u64` & short-circuiting | `+ - * / %` return `errArith` on overflow/underflow/div0; `e * 0` preserves evaluation of non-literal `e`; `&&`, `\|\|`, and `if` short-circuit hoisted statements | `Core.lean:106-156`; `Elab.lean:162-164, 249-259, 301-308` | **Sound** — `(max64 + 1) * 0` trap & guarded `100 / x` tested |
| Multi-word `pubkey` writes | `writeCell` calls `atomize` before writing when RHS reads cells from the target account | `Elab.lean:384-393, 427` | **Sound** — `b.k2 = b.k1; b.k1 = b.k2;` & self-copy tested |

---

## 5. Open Questions & Hardening Notes (Not Counted as Bugs)

1. **`Clock` sysvar data-length guard & signed `unix_timestamp` (`Elab.lean:218-223, 621-623`)**:
   `accountChecks` verifies `clk.key == SysvarC1ock11111111111111111111111111111111` (`3015`) without checking `wLen >= 40`. On live Solana clusters the runtime populates the Clock sysvar with 40 bytes, so this is safe on-chain; in synthetic tests where a mocked Clock account has empty data, words `11, 13, 15` read from the 10,240-byte realloc zero-padding. Additionally, Solana's `Clock::unix_timestamp` is signed `i64` (positive for post-1970 timestamps) while Crust models all scalars as `u64`.
2. **Per-clause display lookup in `Prover.lean:87-88` when using hand-written `.proof.lean` files**:
   `Outcome.verified` (`Prover.lean:91-94`) and `crust_verify` (`Command.lean:135-138`) strictly verify the exact theorem type against `Verified <prog>.program <prog>.specs` and `Obligation`. However, the per-clause status list `Outcome.results` (`Prover.lean:88`) checks `env.contains n && axiomsOk env n` without checking `n`'s theorem type, so a malformed custom `.proof.lean` that omits `crust_verify` and defines `theorem p.go.c.proof : True := trivial` prints `proved go.c` on that line while correctly exiting non-zero with `NOT verified` overall.
3. **Unused-account lint on redundant `Signer` accounts (`Elab.lean:715-721`)**:
   The unused-account loop skips all `Signer` accounts (`if let .signer := a.kind then continue`), relying on the uncompared-signer lint (`signers.all fun a => !st.used.contains s!"{a.decl.name}.key"`). If an instruction declares two signers (`s1: Signer, s2: Signer`) and compares `s1.key` while never referencing `s2` (or declares a `Signer` on a read-only / `permissionless` instruction), `s2` triggers neither lint (reproduced via `two_signers_unused`).
4. **Refilling lamports after `close(s, dst)` in the same instruction (`Elab.lean:474-483`)**:
   `close(s, dst)` drains `s.lamports` and writes `closedDisc` (`0xffffffffffffffff`), relying on the Solana runtime to garbage-collect zero-lamport accounts at transaction end. Nothing prevents subsequent statements in the same instruction from transferring lamports back into `s` (`move_lamports(other, s, amt)`), which would leave `s` un-collected with `wDisc == closedDisc` (rejected by both `init` and normal handlers).
5. **Zero-length instruction data during `Core.dispatch` (`Core.lean:249`)**:
   `dispatch` reads `load64 m (addr ix 8)` before `Handler.run` checks `load64 m (addr ix 0) = h.ixLen`. We verified this never reads unmapped memory even when `ix_len < 8`, because the 32-byte `program_id` immediately follows `ix_data` in Solana's serialized input buffer (`Tester.lean:57`), and any accidental discriminator match against `program_id` bytes is immediately rejected by `Handler.run`'s exact `ixLen` check (`>= 8`) with `errIx`.

---

## 6. Reproduction Commands & Verification Results

From a clean checkout of this branch:

```sh
scripts/check.sh
```

Verified outputs on `Lean 4.36.0` (`611c117`) + `rustc 1.100.1` + `LiteSVM 0.18.2`:
- `lake build CrustSVM crust-svm tests`: exit `0` (`Audit.lean` confirms main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`).
- `lake test`: exit `0` (`all tests passed` — `126/126` assertions passing across `frontendTests`, `semanticsTests`, `tcbAuditTests`, `checkerTests`, and `proverTests`).
- `scripts/check.sh`: exit `0` (`all checks passed` — `counter 4/4`, `ledger 12/12`, `pool 7/7`, `vault 13/13` proved & verified; `1,700` LiteSVM replay vectors with `0 mismatched`; `increment` fixture `12/12 cases agree`).
- **Example ELF SHA-256 Digests (100% byte-identical to `227bdf9`)**:
  - `build/counter.so`: `12e06fcb5567ac18137a16573ce0ce44b1cffba0f4252ec728e2ce3d83563a47`
  - `build/ledger.so`:  `71421645011707ee9caaebbb245d23a81eb9cbb1786adfbdcafac863a93d1a4f`
  - `build/pool.so`:    `fcf89da564c7bc0d745b592f099afae93548f81b3cc0eabe17b1dea856c9e6b2`
  - `build/vault.so`:   `b1fc7b76521ebb4ba0e1557612ac82b96c751d3d7a8f0752f4d620bbbbd3a5be`
