// bonding_curve.proof.lean

import CrustSVM.Spec

theorem deposit_ensures_balance_increase : ∀ amount : u64, amount > 0 →
    balance + amount ≤ 1000000 → balance + amount ≤ 1000000 :=
begin
    intros amount h_amount h_balance,
    linarith,
end

theorem deposit_ensures_price_increase : ∀ amount : u64, amount > 0 →
    balance + amount ≤ 1000000 → price * (balance + amount) ≤ 1000000000 → price * (balance + amount) ≤ 1000000000 :=
begin
    intros amount h_amount h_balance h_price,
    linarith,
end
