import AmmMath.TickMath

/-!
# Lean Directory bounty b-036

`AmmMath.TickMath.sqrtPriceAtTick_strictMono`: Raydium CLMM's `sqrtPriceAtTick`
is strictly increasing over `[MIN_TICK, MAX_TICK]`, replacing the exhaustive
JavaScript sweep over all 887,273 ticks.

## The argument

`ratioAtAbsTick a` seeds a Q64.64 value from bit 0 of `a` and multiplies by one
truncating factor `r ↦ r * c / 2^64` per set bit `1..18`, so incrementing `a`
rewrites a whole run of trailing bits. The proof is a single-step argument.

For `a + 1 < 2^19`, let `k` be the length of `a`'s run of trailing ones
(`trailing`), so `a` and `a + 1` agree above bit `k`, and on bits `0..k` they
are exactly `2^k - 1` and `2^k` (`bits_succ`). Split the fold there
(`ratio_split`): the prefixes are then two closed numbers, and the 19 pairs are
checked as literals (`gap_lit`) — the prefix for `2^k - 1` exceeds the prefix
for `2^k` by a gap that stays at least 1 after every remaining factor is applied
to it. `applyBits_gap` carries that gap through the shared suffix, because each
truncating step maps a gap `g` to at least `g * c / 2^64`. Hence
`ratioAtAbsTick (a + 1) < ratioAtAbsTick a`, and `ratio_anti` by induction.

Three cases finish it. Both ticks non-positive: the ratio is the price, and it
is strictly decreasing in `|t|`. Both positive: `div_strict` shows
`U128_MAX / ·` is strictly decreasing on `(0, 2^64]` — the quotient is at least
`2^64 - 1`, which bounds the smaller divisor, so a divisor one smaller lifts the
quotient by at least one. Straddling zero: the left side is at most `2^64` and
the right side is at least `U128_MAX / BIT0_FACTOR > 2^64`.

The proof introduces no new axioms and uses only the standard three:
`propext`, `Classical.choice` and `Quot.sound`.

The shape of this argument follows the accepted proof of bounty b-031
(`sqrt_price_from_tick_index`, pull request 74) in the same package; the
constants, the inversion branch and the lemmas here are Raydium's.
-/
open AmmMath.TickMath

namespace B036

/-! ### Truncating-step arithmetic -/

theorem factors_le : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by decide

theorem mulShift_le_self {r c : Nat} (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

/-- A truncating step `x ↦ x*c/2^64` carries a gap `g` to at least `g*c/2^64`. -/
theorem mulShift_gap {x y g c : Nat} (h : x + g ≤ y) :
    mulShift x c + mulShift g c ≤ mulShift y c := by
  unfold mulShift
  refine Nat.le_trans Nat.div_add_div_le_add_div (Nat.div_le_div_right ?_)
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right c h

/-! ### Splitting and comparing the fold -/

theorem applyBits_append (a : Nat) (l1 l2 : List (Nat × Nat)) (r : Nat) :
    applyBits a (l1 ++ l2) r = applyBits a l2 (applyBits a l1 r) := by
  induction l1 generalizing r with
  | nil => rfl
  | cons p rest ih => obtain ⟨i, c⟩ := p; simp only [List.cons_append, applyBits]; exact ih _

theorem applyBits_congr (a b : Nat) (l : List (Nat × Nat)) (r : Nat)
    (h : ∀ p ∈ l, a.testBit p.1 = b.testBit p.1) : applyBits a l r = applyBits b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [applyBits]
    rw [h (i, c) (List.mem_cons_self ..)]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Steps common to `a` and `b` carry a gap to at least its image under every one of them. -/
theorem applyBits_gap (a b : Nat) :
    ∀ (l : List (Nat × Nat)) (x y g : Nat), (∀ p ∈ l, a.testBit p.1 = b.testBit p.1) →
      (∀ p ∈ l, p.2 ≤ Q64) → x + g ≤ y →
      applyBits a l x + applyAll l g ≤ applyBits b l y := by
  intro l
  induction l with
  | nil => intro x y g _ _ h; exact h
  | cons p rest ih =>
    intro x y g hab hc h
    obtain ⟨i, c⟩ := p
    simp only [applyBits, applyAll]
    refine ih _ _ _ (fun q hq => hab q (List.mem_cons_of_mem _ hq))
      (fun q hq => hc q (List.mem_cons_of_mem _ hq)) ?_
    rw [hab (i, c) (List.mem_cons_self ..)]
    split
    · exact mulShift_gap h
    · exact Nat.le_trans
        (Nat.add_le_add_left (mulShift_le_self (hc (i, c) (List.mem_cons_self ..))) x) h


/-- Incrementing past a run of trailing ones: bits `0..k-1` clear, bit `k` sets,
higher bits unchanged. -/
theorem bits_succ (t k : Nat) (hlow : ∀ i < k, t.testBit i = true) (hk : t.testBit k = false) :
    (∀ i, i < k → (t + 1).testBit i = false) ∧ (t + 1).testBit k = true ∧
      (∀ i, k < i → (t + 1).testBit i = t.testBit i) ∧ 2 ^ k ≤ t + 1 := by
  have hmod : t % 2 ^ (k + 1) = 2 ^ k - 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < k
    · simp [hi, hlow i hi, show i < k + 1 by omega]
    · by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hi, show ¬ i < k + 1 by omega]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hlt : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
  have hlt2 : 2 ^ k < 2 ^ (k + 1) := by omega
  have ht : t = 2 ^ (k + 1) * (t / 2 ^ (k + 1)) + (2 ^ k - 1) := by
    rw [← hmod]; exact (Nat.div_add_mod t _).symm
  generalize t / 2 ^ (k + 1) = h at ht
  have ht1 : t + 1 = 2 ^ (k + 1) * h + 2 ^ k := by omega
  have b0 : ∀ i, t.testBit i = if i < k + 1 then decide (i < k) else h.testBit (i - (k + 1)) := by
    intro i; rw [ht, Nat.testBit_two_pow_mul_add _ hlt, Nat.testBit_two_pow_sub_one]
  have b1 : ∀ i, (t + 1).testBit i = if i < k + 1 then decide (k = i) else h.testBit (i - (k + 1)) := by
    intro i; rw [ht1, Nat.testBit_two_pow_mul_add _ hlt2, Nat.testBit_two_pow]
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, by omega⟩
  · rw [b1]; simp [show i < k + 1 by omega, show k ≠ i by omega]
  · rw [b1]; simp
  · rw [b0, b1]; simp [show ¬ i < k + 1 by omega]

/-- Either there is a run of trailing ones ending at or below `n`, or bits `0..n` are all set. -/
theorem trailing_aux (t : Nat) : ∀ n,
    (∃ k, k ≤ n ∧ (∀ i < k, t.testBit i = true) ∧ t.testBit k = false) ∨
      (∀ i ≤ n, t.testBit i = true) := by
  intro n
  induction n with
  | zero =>
    by_cases h : t.testBit 0 = true
    · exact Or.inr (fun i hi => by rw [show i = 0 by omega]; exact h)
    · exact Or.inl ⟨0, Nat.le_refl _, (fun i hi => absurd hi (Nat.not_lt_zero i)), by simpa using h⟩
  | succ n ih =>
    rcases ih with ⟨k, hk, h1, h2⟩ | hall
    · exact Or.inl ⟨k, by omega, h1, h2⟩
    · by_cases h : t.testBit (n + 1) = true
      · refine Or.inr (fun i hi => ?_)
        rcases Nat.lt_or_ge i (n + 1) with h' | h'
        · exact hall i (by omega)
        · rw [show i = n + 1 by omega]; exact h
      · exact Or.inl ⟨n + 1, Nat.le_refl _, (fun i hi => hall i (by omega)), by simpa using h⟩

/-- Every `t` with `t + 1 < 2 ^ 19` has a run of `k ≤ 18` trailing ones. -/
theorem trailing (t : Nat) (ht : t + 1 < 2 ^ 19) :
    ∃ k, k ≤ 18 ∧ (∀ i < k, t.testBit i = true) ∧ t.testBit k = false := by
  rcases trailing_aux t 18 with h | hall
  · exact h
  · exfalso
    have hmod : t % 2 ^ 19 = 2 ^ 19 - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < 19
      · simp [hi, hall i (by omega)]
      · simp [hi]
    have := Nat.mod_le t (2 ^ 19)
    omega



/-! ### The ratio prefix and the 19 literal gap facts -/

/-- The ratio after the initial value and the factors for bits `1..k`. -/
def pref (a k : Nat) : Nat :=
  applyBits a (FACTORS.take k) (if a.testBit 0 then BIT0_FACTOR else Q64)

theorem take_mem : ∀ k, k < 19 → ∀ p ∈ FACTORS.take k, 1 ≤ p.1 ∧ p.1 ≤ k := by decide

theorem drop_mem : ∀ k, k < 19 → ∀ p ∈ FACTORS.drop k, k < p.1 ∧ p.1 ≤ 18 := by decide

/-- With bits `0..k-1` set the prefix beats the prefix with only bit `k` set, and that
gap survives every remaining factor. Checked for each of the 19 values of `k`. -/
theorem gap_lit : ∀ k, k < 19 →
    pref (2 ^ k) k ≤ pref (2 ^ k - 1) k ∧
      1 ≤ applyAll (FACTORS.drop k) (pref (2 ^ k - 1) k - pref (2 ^ k) k) := by
  decide

/-- Splitting the whole fold at `k`. -/
theorem ratio_split (b k : Nat) : ratioAtAbsTick b = applyBits b (FACTORS.drop k) (pref b k) := by
  unfold ratioAtAbsTick pref
  rw [← applyBits_append, List.take_append_drop]

/-! ### The single step -/

theorem ratio_step (a : Nat) (ha1 : a + 1 < 2 ^ 19) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  obtain ⟨k, hk18, hlow, hk⟩ := trailing a ha1
  obtain ⟨hb0, hbk, hhi, -⟩ := bits_succ a k hlow hk
  have hA : ∀ j, j ≤ k → a.testBit j = (2 ^ k - 1 : Nat).testBit j := by
    intro j hj
    rw [Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [h, hlow j h]
    · subst h; simp [hk]
  have hA1 : ∀ j, j ≤ k → (a + 1).testBit j = (2 ^ k : Nat).testBit j := by
    intro j hj
    rw [Nat.testBit_two_pow]
    rcases Nat.lt_or_eq_of_le hj with h | h
    · simp [hb0 j h, show ¬ (k = j) by omega]
    · subst h; simp [hbk]
  have hpa : pref a k = pref (2 ^ k - 1) k := by
    unfold pref
    rw [hA 0 (Nat.zero_le _)]
    exact applyBits_congr _ _ _ _ (fun p hp => hA p.1 (take_mem k (by omega) p hp).2)
  have hpa1 : pref (a + 1) k = pref (2 ^ k) k := by
    unfold pref
    rw [hA1 0 (Nat.zero_le _)]
    exact applyBits_congr _ _ _ _ (fun p hp => hA1 p.1 (take_mem k (by omega) p hp).2)
  obtain ⟨hle, hone⟩ := gap_lit k (by omega)
  have hgap := applyBits_gap (a + 1) a (FACTORS.drop k)
    (pref (2 ^ k) k) (pref (2 ^ k - 1) k) (pref (2 ^ k - 1) k - pref (2 ^ k) k)
    (fun p hp => hhi p.1 (drop_mem k (by omega) p hp).1)
    (fun p hp => factors_le p (List.mem_of_mem_drop hp))
    (by omega)
  rw [ratio_split (a + 1) k, ratio_split a k, hpa, hpa1]
  omega

theorem ratio_anti : ∀ b a : Nat, a < b → b < 2 ^ 19 → ratioAtAbsTick b < ratioAtAbsTick a := by
  intro b
  induction b with
  | zero => intro a h; omega
  | succ n ih =>
    intro a hab hb
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with h | h
    · exact Nat.lt_trans (ratio_step n (by omega)) (ih a h (by omega))
    · subst h; exact ratio_step a (by omega)

/-! ### The positive branch: `U128_MAX / ·` is strictly decreasing on `(0, 2^64]` -/

theorem ratio_bounds (a : Nat) : 0 < ratioAtAbsTick a ∧ ratioAtAbsTick a ≤ Q64 := by
  have h := sqrt_price_at_tick_well_defined (a : Int)
  simpa using ⟨h.1, h.2.1⟩

theorem div_strict {r r' : Nat} (h0 : 0 < r') (h : r' < r) (hr : r ≤ Q64) :
    U128_MAX / r < U128_MAX / r' := by
  have hr0 : 0 < r := by omega
  have hq : Q64 - 1 ≤ U128_MAX / r := by
    refine (Nat.le_div_iff_mul_le hr0).2 ?_
    have hm : (Q64 - 1) * r ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul_left _ hr
    unfold Q64 at hm ⊢; unfold U128_MAX; omega
  have hmul : U128_MAX / r * r ≤ U128_MAX := Nat.div_mul_le_self _ _
  have hge : U128_MAX / r ≤ U128_MAX / r * (r - r') :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hexp : U128_MAX / r * r = U128_MAX / r * r' + U128_MAX / r * (r - r') := by
    rw [← Nat.mul_add]; congr 1; omega
  have hr'le : r' ≤ Q64 - 1 := by unfold Q64 at hr ⊢; omega
  have hkey : (U128_MAX / r + 1) * r' ≤ U128_MAX := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have := (Nat.le_div_iff_mul_le h0).2 hkey
  omega

theorem ratio_one : ratioAtAbsTick 1 = BIT0_FACTOR := by decide

theorem q64_lt : Q64 < U128_MAX / BIT0_FACTOR := by decide

end B036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  unfold sqrtPriceAtTick
  rcases Int.lt_or_le t' 1 with hc | hc
  · rw [ite_eq_right (by omega : ¬ (0 < t)), ite_eq_right (by omega : ¬ (0 < t'))]
    exact B036.ratio_anti t.natAbs t'.natAbs (by omega) (by omega)
  · have hpos' : 0 < t' := by omega
    have hb : ratioAtAbsTick t'.natAbs ≤ BIT0_FACTOR := by
      rcases Nat.lt_or_eq_of_le (show 1 ≤ t'.natAbs by omega) with h | h
      · exact Nat.le_of_lt (B036.ratio_one ▸ B036.ratio_anti t'.natAbs 1 h (by omega))
      · rw [← h]; exact Nat.le_of_eq B036.ratio_one
    rcases Int.lt_or_le 0 t with ht | ht
    · rw [ite_eq_left ht, ite_eq_left hpos']
      exact B036.div_strict (B036.ratio_bounds t'.natAbs).1
        (B036.ratio_anti t'.natAbs t.natAbs (by omega) (by omega))
        (B036.ratio_bounds t.natAbs).2
    · rw [ite_eq_right (by omega : ¬ (0 < t)), ite_eq_left hpos']
      have h1 : ratioAtAbsTick t.natAbs ≤ Q64 := (B036.ratio_bounds t.natAbs).2
      have h2 : U128_MAX / BIT0_FACTOR ≤ U128_MAX / ratioAtAbsTick t'.natAbs :=
        Nat.div_le_div_left hb (B036.ratio_bounds t'.natAbs).1
      have h3 := B036.q64_lt
      omega
