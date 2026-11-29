module

public import Fourfold.Basic

/-!
# Four-fold sums in the three stages of the negative-point construction
-/

public section

namespace Fourfold

open Finset

/-- Inserting `-s` shifts the `j`-sum interval left by `s`. If it reaches the old
`(j + 1)`-sum interval, their union runs from the shifted minimum to the old maximum. -/
private theorem sums_insert_neg_interval {j : ℕ} {A : Finset ℤ} {s a b c d : ℤ}
    (hs : -s ∉ A) (hj : sums j A = Icc a b) (hsucc : sums (j + 1) A = Icc c d)
    (hlo : a - s ≤ c) (hhi : b - s ≤ d) (hjoin : c ≤ b - s + 1) :
    sums (j + 1) (insert (-s) A) = Icc (a - s) d := by
  rw [sums_insert hs, hsucc, hj, image_add_icc, union_comm]
  simpa only [neg_add_eq_sub] using icc_union_icc hlo hhi hjoin

/-- The three upper bounds ensure that the intervals meet at each insertion. -/
private theorem parent_four_of_bounds {m p q r : ℤ} (hm : 7 ≤ m) (hp : 1 ≤ p)
    (hpq : p < q) (hqr : q < r) (hpgap : p ≤ m - 1) (hqgap : q ≤ 2 * m - 3 + p)
    (hrgap : r ≤ 3 * m - 6 + p + q) :
    sums 4 (parent m p q r) = Icc (-p - q - r) (4 * m - 10) := by
  let B₀ := insert (-p) (block m)
  let B := insert (-q) B₀
  have hpI : -p ∉ block m := by
    simp only [block, mem_Icc]
    omega
  have hqB₀ : -q ∉ B₀ := by
    simp only [B₀, mem_insert, block, mem_Icc]
    omega
  have hrB : -r ∉ B := by
    simp only [B, B₀, mem_insert, block, mem_Icc]
    omega

  have oneI : sums 1 (block m) = Icc 0 (m - 1) := sums_one _
  have twoB₀ : sums 2 B₀ = Icc (-p) (2 * m - 3) := by
    rw [← zero_sub p]
    apply sums_insert_neg_interval hpI oneI (block_two hm) <;> omega
  have threeB₀ : sums 3 B₀ = Icc (1 - p) (3 * m - 6) := by
    apply sums_insert_neg_interval hpI (block_two hm) (block_three hm) <;> omega
  have fourB₀ : sums 4 B₀ = Icc (3 - p) (4 * m - 10) := by
    apply sums_insert_neg_interval hpI (block_three hm) (block_four hm) <;> omega

  have threeB : sums 3 B = Icc (-p - q) (3 * m - 6) := by
    apply sums_insert_neg_interval hqB₀ twoB₀ threeB₀ <;> omega
  have fourB : sums 4 B = Icc (1 - p - q) (4 * m - 10) := by
    apply sums_insert_neg_interval hqB₀ threeB₀ fourB₀ <;> omega
  apply sums_insert_neg_interval hrB threeB fourB <;> omega

/-- Stage one moves three consecutive negative points together. -/
theorem stage_one (m p : ℤ) (hm : 7 ≤ m) (hp : 1 ≤ p) (hp' : p ≤ m - 1) :
    sums 4 (parent m p (p + 1) (p + 2)) = Icc (-p - (p + 1) - (p + 2)) (4 * m - 10) := by
  apply parent_four_of_bounds <;> omega

/-- Stage two fixes `p = m - 1` and moves the consecutive points `-q` and `-(q + 1)`. -/
theorem stage_two (m q : ℤ) (hm : 7 ≤ m) (hq : m ≤ q) (hq' : q ≤ 3 * m - 4) :
    sums 4 (parent m (m - 1) q (q + 1)) = Icc (-(m - 1) - q - (q + 1)) (4 * m - 10) := by
  apply parent_four_of_bounds <;> omega

/-- Stage three fixes `p = m - 1` and `q = 3 * m - 4` and moves `-r`. -/
theorem stage_three (m r : ℤ) (hm : 7 ≤ m) (hr : 3 * m - 3 ≤ r) (hr' : r ≤ 7 * m - 11) :
    sums 4 (parent m (m - 1) (3 * m - 4) r) = Icc (-(m - 1) - (3 * m - 4) - r) (4 * m - 10) := by
  apply parent_four_of_bounds <;> omega

end Fourfold
