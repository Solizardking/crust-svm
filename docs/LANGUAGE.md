# Language reference

```text
program name {
  error { NotOwner, TooMuch }              // codes 6000, 6001, … in order
  const FEE: u64 = 30;

  state Vault {                            // 8-byte discriminator, then the fields in order
    owner_key: pubkey,
    amount: u64,
    open: bool,                            // stored as an 8-byte word
    invariant bounded: amount <= 1000000,
  }

  fn half(x: u64) -> u64 { x / 2 }         // pure, inlined

  instruction put(n: u64)
    accounts { mut vault: Vault, who: Signer, clock: Clock }
    ensures name: vault.amount == old(vault.amount) + n
  { … }
}
```

## Types

`u64`, `bool`, `pubkey`. No implicit conversions. Integer literals may contain `_`,
and `U64_MAX` is predefined. A string literal holding a base58 address is a `pubkey`.

## Accounts

`[init] [mut] name: Kind`, where `init` implies `mut`. At most 16 accounts, all distinct; passing the
same account twice is rejected.

| Kind | Checked before the body runs |
|---|---|
| a `state` type | owned by this program, exact size, discriminator; with `init`, the discriminator must still be zero and all fields are then zeroed |
| `Signer` | signed the transaction |
| `Clock` | is the clock sysvar; gives `slot`, `epoch`, `unix_timestamp` |
| `Account` | nothing beyond `mut` |

`mut` also checks that the account is writable. Every account has `.key`, `.owner`, `.lamports`,
`.is_signer` and `.is_writable`. `program_id` is the running program.

`Account` is unchecked on purpose. Compare its key or owner yourself if it matters.

## Statements

- `let x = e;`, `let mut x = e;`, and `=`, `+=`, `-=`, `*=`, `/=`, `%=` on variables and fields
- `require cond else Error;` and `fail Error;`
- `if cond { … } else { … }`
- `for i in 0..8 { … }`: constant bounds, unrolled, at most 64 iterations
- `move_lamports(from, to, amount);`: `from` must be a state account of this program
- `close(account, to);`: moves all lamports out and overwrites the discriminator

Overflow, underflow and division by zero fail with `ArithmeticOverflow`. `&&` and `||`
short-circuit. `min` and `max` are built in.

## Specifications

`ensures [name:] formula` is a promise about every successful run. Plain account fields mean the state
after the instruction and `old(e)` the state before. Formulas use the same operators plus `==>`, over
unbounded integers. Unnamed clauses are called `ensures_1`, `ensures_2`, and so on.

Formulas can also use `account.is_signer` and `account.is_writable`. Each `Signer` account adds a clause
of its own, `<account>_signed`, so `prove` reports whether every declared signer really has to sign.

An `invariant` in a `state` type is assumed for initialised accounts and proved for every account the
instruction may change.

## Errors

Generated checks use Anchor's codes: 3000 already initialised, 3002 wrong discriminator, 3003 wrong
size, 3006 not writable, 3007 wrong owner, 3010 not a signer, 3015 wrong sysvar. Malformed input
returns the runtime's own errors, such as `NotEnoughAccountKeys` and `InvalidInstructionData`.

## Lints

`crust-svm check` warns when an instruction changes state without requiring a signer (write
`permissionless instruction` if that is intended), when a signer's key is never compared with
anything, when an account, argument or error is unused, and when an instruction promises nothing.
`--deny-warnings` turns these into errors.

## Hand-written proofs

If `x.proof.lean` sits next to `x.crust`, `prove` runs it:

```lean
import CrustSVM
crust_file "x.crust"

theorem x.put.name.proof : x.put.name := by
  crust_unfold x.put.name   -- leaves plain arithmetic about the state before the instruction
  …

crust_verify x              -- automates the rest and proves `x.verified`
```
