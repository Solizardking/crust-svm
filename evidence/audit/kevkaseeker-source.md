# crust-svm-2: elaborator audit, option A (bugs + regression tests + fixes)

Contributor: @kevkaseeker-source. Slot `crust-svm-2` ([#4](https://github.com/Solizardking/crust-svm/issues/4)).
Done before activation; nothing is owed unless the slot is activated.

Baseline `227bdf925efd327585ab422a1485e68c552bdb52`. Reviewed against `docs/LANGUAGE.md`:
`CrustSVM/Frontend/Elab.lean`, `CrustSVM/Frontend/Syntax.lean`, `CrustSVM/Core.lean`.

## Confirmed and fixed in this PR

Each finding was reproduced with `crust-svm check`, `core`, `build` and `prove` at the baseline,
together with a control showing that the stricter form is already rejected elsewhere.

| # | Baseline behaviour | Control at baseline | After this PR |
|---|---|---|---|
| 1 | `let y: bool = x + 1;` inside a `fn` body or `if` branch is accepted; the annotation is parsed and dropped (`Syntax.lean` `block`). `check`, `build`, `prove` all pass. | Same line as a statement: `` `y` is declared bool, found u64 `` | Rejected with the same message |
| 2 | `for s in 0..2 { s.v += s; }` with an account `s` is accepted; `s.v` is the account, bare `s` the counter. Same for a block `let`. | `let s = 0;`: `` `s` is already the name of an account `` | Rejected with the same message |
| 3 | `state Unused { x: u64, invariant broken: nope == 1, }` passes `check`, `build` and `prove` when no instruction uses `Unused`. | The same invariant on a used state is rejected | `` unknown name `nope` in a specification `` |
| 4 | `go(x: u64) { let x = 1; s.v = x; }`: no unused-argument lint, because reading the local `x` marked the argument `x` as used. | Without the `let`: `` argument `x` is never used `` | Warns. `let x = x + 1;` still counts as a use |

Regression tests: six new cases in `Tests.lean` (`frontendTests`). Results on Windows 11, Lean
4.36.0: `lake test` 53/53 (47 existing + 6), `scripts/check.sh` exit 0, 1,700 replay vectors with 0
mismatched, and the four example ELFs are byte-identical to the baseline:

```
counter 12e06fcb5567ac18137a16573ce0ce44b1cffba0f4252ec728e2ce3d83563a47
ledger  71421645011707ee9caaebbb245d23a81eb9cbb1786adfbdcafac863a93d1a4f
pool    fcf89da564c7bc0d745b592f099afae93548f81b3cc0eabe17b1dea856c9e6b2
vault   b1fc7b76521ebb4ba0e1557612ac82b96c751d3d7a8f0752f4d620bbbbd3a5be
```

None of the fixes touches `Core.lean`, the proofs or the lowering.

## Not in this PR

- Two related findings about how a name in a proved `ensures` can be made to mean something other than
  the documented built-in. They are reported privately to the maintainer first, since the
  repository has no security policy.
- Two questions, not bugs: the signer lint counts a read of `who.key` as a comparison
  (`docs/LANGUAGE.md` says "compared"), and `Clock.unix_timestamp` is read as `u64` although
  Solana stores it as `i64`.

## Not reviewed

`Lower.lean`, `LowerCorrect.lean`, `Pipeline.lean`, `Prover.lean`, `Idl.lean`, `Tester.lean`,
`Main.lean`, the harness and the `lean-svm` dependency. The fixes are checked by tests, not
proved: the elaborator remains outside what the theorems cover.

AI disclosure: Grok proposed the candidate findings from a read of the source. Claude (Anthropic)
reproduced each one locally, wrote the fixes and tests, and ran the checks above.
