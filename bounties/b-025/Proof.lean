import Poc.Amm

/-!
# Lean Directory bounty b-025

`Poc.Amm.addLiq_removeLiq_le_deposit`: depositing `(a0, a1)` with `addLiq` and
immediately burning exactly the shares it minted with `removeLiq` never pays out
more than was deposited, in either mint branch. This closes row A-19 of
`proofs/INVARIANT-LEDGER.md`, which recorded the bound as plausible but unproved.

## The argument

Both branches reduce to one fact (`payout_le`): burning `m` shares against the
post-deposit reserve `r + a` and supply `S + m` pays `m * (r + a) / (S + m)`,
which is at most `a` as soon as `m * r` is at most `a * S`, since then
`m * (r + a) = m * r + m * a` is at most `a * S + m * a = (S + m) * a`.

On a non-empty pool the mint is `min (a0 * S / r0) (a1 * S / r1)`, so it is
bounded by the quotient measured on whichever reserve is in play, and
`(a * S / r) * r` is at most `a * S` (`key_of_le`) -- true even when that reserve
is zero, since division by zero is zero.

On an empty pool the hypothesis forces both reserves to zero, so the payout is
`m * a / m` with `m = Nat.sqrt (a0 * a1)`, at most `a` directly. The hypothesis
is what rules out the ledger's counterexample A-15, where a zero-share pool still
holding reserves would price a first deposit against nothing.
-/

namespace B025

/-- Pro-rata payout bound: if the minted shares `m` are priced so that
`m * r ≤ a * S`, then burning them against the post-deposit reserve `r + a`
and supply `S + m` pays out at most the deposit `a`. -/
theorem payout_le (m r a S : Nat) (key : m * r ≤ a * S) :
    m * (r + a) / (S + m) ≤ a := by
  apply Nat.div_le_of_le_mul
  calc m * (r + a) = m * r + m * a := Nat.mul_add m r a
    _ ≤ a * S + m * a := Nat.add_le_add_right key _
    _ = S * a + m * a := by rw [Nat.mul_comm a S]
    _ = (S + m) * a := (Nat.add_mul S m a).symm

/-- A mint bounded by `a * S / r` is priced against the reserve `r` it is
measured on. Division by a zero reserve is zero, so no positivity is needed. -/
theorem key_of_le (m a S r : Nat) (h : m ≤ a * S / r) : m * r ≤ a * S :=
  Nat.le_trans (Nat.mul_le_mul_right r h) (Nat.div_mul_le_self _ _)

end B025

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  unfold addLiq removeLiq
  split
  · rename_i h0
    obtain ⟨hr0, hr1⟩ := hempty h0
    simp only [hr0, hr1, Nat.min_self, Nat.zero_add]
    exact ⟨Nat.div_le_of_le_mul (Nat.le_refl _), Nat.div_le_of_le_mul (Nat.le_refl _)⟩
  · rename_i h0
    simp only [Nat.min_eq_left (Nat.le_add_left _ _)]
    exact ⟨B025.payout_le _ p.r0 a0 p.shares
             (B025.key_of_le _ a0 p.shares p.r0 (Nat.min_le_left _ _)),
           B025.payout_le _ p.r1 a1 p.shares
             (B025.key_of_le _ a1 p.shares p.r1 (Nat.min_le_right _ _))⟩
