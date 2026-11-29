module

public import Fourfold.Gradient

/-!
# Moving one point in the presence of `q` large tags

A four-sum using `i` tags has `q.choose i` choices of tags. Moving a point
beyond a block changes each of the two-, three-, and four-sum counts by at
most one. The resulting bound on a weight increment controls the deficit
needed to reach each integer between the endpoint weights.
-/

@[expose] public section

namespace Fourfold

open Finset

/-- The four-sum count weighted by choices of large tags. -/
def weight (q : ℕ) (B : Finset ℤ) : ℤ :=
  ((sums 4 B).card : ℤ) + (q : ℤ) * (sums 3 B).card +
    (q.choose 2 : ℤ) * (sums 2 B).card + (q.choose 3 : ℤ) * B.card + q.choose 4

/-- The weighted count for a block of length `m` with `r` large tags. -/
def cap (r : ℕ) (m : ℤ) : ℤ :=
  4*m - 15 + (r : ℤ) * (3*m - 8) + (r.choose 2 : ℤ) * (2*m - 3) +
    (r.choose 3 : ℤ) * m + r.choose 4

/-- The sum of the coefficients of the three rows that can grow. -/
def weightStep (q : ℕ) : ℤ := 1 + (q : ℤ) + q.choose 2

theorem weight_block_of_four (q : ℕ) {m : ℤ} (hm : 4 ≤ m) : weight q (block m) = cap q m := by
  rw [weight, cap, block_four_of_four hm, block_three_of_four hm, block_two_of_four hm]
  simp (disch := omega) only [block, Int.card_Icc, Int.toNat_of_nonneg]
  grind

theorem weight_block (q : ℕ) {m : ℤ} (hm : 7 ≤ m) : weight q (block m) = cap q m :=
  weight_block_of_four q (by omega)

/-- Each translated row contributes the smaller of its length and its overhang. -/
theorem weight_block_formula_of_four (q : ℕ) {m v : ℤ} (hm : 4 ≤ m) (hv : m ≤ v) :
    weight q (insert v (block m)) = cap q m + min (3*m - 8) (v - m + 4) +
      (q : ℤ) * min (2*m - 3) (v - m + 3) + (q.choose 2 : ℤ) * min m (v - m + 2) +
      q.choose 3 := by
  have hfresh : v ∉ block m := by simp only [block, mem_Icc]; omega
  rw [weight, sums_insert (j := 3) hfresh, sums_insert (j := 2) hfresh,
    sums_insert (j := 1) hfresh, card_insert_of_notMem hfresh]
  simp only [Nat.reduceAdd, block_four_of_four hm, block_three_of_four hm, block_two_of_four hm, sums_one]
  simp only [block, image_add_icc, Nat.cast_add, Nat.cast_one]
  rw [card_interval_union (by omega) (by omega) (by omega) (by omega),
    card_interval_union (by omega) (by omega) (by omega) (by omega),
    card_interval_union (by omega) (by omega) (by omega) (by omega), Int.card_Icc]
  simp (disch := omega) only [Int.toNat_of_nonneg, cap]
  grind

@[inherit_doc weight_block_formula_of_four]
theorem weight_block_formula (q : ℕ) {m v : ℤ} (hm : 7 ≤ m) (hv : m ≤ v) :
    weight q (insert v (block m)) = cap q m + min (3*m - 8) (v - m + 4) +
      (q : ℤ) * min (2*m - 3) (v - m + 3) + (q.choose 2 : ℤ) * min m (v - m + 2) +
      q.choose 3 :=
  weight_block_formula_of_four q (by omega) hv

/-- The starting point completes the block of length `m + 1`. -/
theorem weight_block_start_of_four (q : ℕ) {m : ℤ} (hm : 4 ≤ m) :
    weight q (insert m (block m)) = cap q (m + 1) := by
  rw [← weight_block_of_four q (show 4 ≤ m + 1 by omega)]
  congr 1
  ext x
  simp only [block, mem_insert, mem_Icc]
  omega

@[inherit_doc weight_block_start_of_four]
theorem weight_block_start (q : ℕ) {m : ℤ} (hm : 7 ≤ m) :
    weight q (insert m (block m)) = cap q (m + 1) :=
  weight_block_start_of_four q (by omega)

/-- At the last point all three translated rows contribute their full lengths. -/
theorem weight_block_end_of_four (q : ℕ) {m : ℤ} (hm : 4 ≤ m) :
    weight q (insert (4*m - 9) (block m)) = cap (q + 1) m := by
  rw [weight_block_formula_of_four q hm (by omega)]
  simp (disch := omega) only [min_eq_left, cap]
  rw [Nat.choose_succ_succ q 3, Nat.choose_succ_succ q 2, Nat.choose_succ_succ q 1]
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  grind

@[inherit_doc weight_block_end_of_four]
theorem weight_block_end (q : ℕ) {m : ℤ} (hm : 7 ≤ m) :
    weight q (insert (4*m - 9) (block m)) = cap (q + 1) m :=
  weight_block_end_of_four q (by omega)

/-- Moving one point to the right increases the weight by at most `weightStep q`. -/
theorem weight_block_step_of_four (q : ℕ) {m v : ℤ} (hm : 4 ≤ m) (hv : m ≤ v) :
    weight q (insert (v + 1) (block m)) ≤ weight q (insert v (block m)) + weightStep q := by
  rw [weight_block_formula_of_four q hm (show m ≤ v + 1 by omega), weight_block_formula_of_four q hm hv,
    weightStep]
  have step (c i : ℤ) : min c (v + 1 - m + i) ≤ min c (v - m + i) + 1 := by omega
  have h₄ := step (3*m - 8) 4
  have h₃ := Int.mul_le_mul_of_nonneg_left (step (2*m - 3) 3) (Int.natCast_nonneg q)
  have h₂ := Int.mul_le_mul_of_nonneg_left (step m 2) (Int.natCast_nonneg (q.choose 2))
  simp only [mul_add, mul_one] at h₃ h₂
  omega

@[inherit_doc weight_block_step_of_four]
theorem weight_block_step (q : ℕ) {m v : ℤ} (hm : 7 ≤ m) (hv : m ≤ v) :
    weight q (insert (v + 1) (block m)) ≤ weight q (insert v (block m)) + weightStep q :=
  weight_block_step_of_four q (by omega) hv

/-- For an integer sequence with upward steps at most `D`, the first value at or
above the target overshoots it by at most `D - 1`. -/
theorem discrete_intermediate_value (f : ℤ → ℤ) {a b t D : ℤ} (hab : a ≤ b) (hD : 0 < D)
    (hstep : ∀ v, a ≤ v → v < b → f (v + 1) ≤ f v + D) (hlo : f a ≤ t) (hhi : t ≤ f b) :
    ∃ v d : ℤ, a ≤ v ∧ v ≤ b ∧ 0 ≤ d ∧ d ≤ D - 1 ∧ f v - d = t := by
  induction b, hab using Int.leInduction with
  | base => exact ⟨a, 0, le_rfl, le_rfl, le_rfl, by omega, by omega⟩
  | succ b hab ih =>
    by_cases hprev : t ≤ f b
    · obtain ⟨v, d, hv, hvb, hd, hdD, he⟩ := ih (fun v hv hvb => hstep v hv (by omega)) hprev
      exact ⟨v, d, hv, by omega, hd, hdD, he⟩
    · have := hstep b hab (by omega)
      exact ⟨b + 1, f (b + 1) - t, by omega, le_rfl, by omega, by omega, by omega⟩

/-- The moving point and an integer deficit less than one full step cover the
interval between the two consecutive tag caps. -/
theorem weight_block_bridge_of_four {q : ℕ} {m t : ℤ} (hm : 4 ≤ m) (hlo : cap q (m + 1) ≤ t)
    (hhi : t ≤ cap (q + 1) m) :
    ∃ v d : ℤ, m ≤ v ∧ v ≤ 4*m - 9 ∧ 0 ≤ d ∧ d ≤ weightStep q - 1 ∧
      weight q (insert v (block m)) - d = t := by
  apply discrete_intermediate_value (fun v => weight q (insert v (block m))) (by omega)
    (by unfold weightStep; omega) (fun v hv _ => weight_block_step_of_four q hm hv)
  · rwa [weight_block_start_of_four q hm]
  · rwa [weight_block_end_of_four q hm]

@[inherit_doc weight_block_bridge_of_four]
theorem weight_block_bridge {q : ℕ} {m t : ℤ} (hm : 7 ≤ m) (hlo : cap q (m + 1) ≤ t)
    (hhi : t ≤ cap (q + 1) m) :
    ∃ v d : ℤ, m ≤ v ∧ v ≤ 4*m - 9 ∧ 0 ≤ d ∧ d ≤ weightStep q - 1 ∧
      weight q (insert v (block m)) - d = t :=
  weight_block_bridge_of_four (by omega) hlo hhi

end Fourfold
