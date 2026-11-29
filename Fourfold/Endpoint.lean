module

public import Fourfold.Basic

public section

namespace Fourfold

open Finset

/-- The final parent has `11 * m - 12` distinct sums of three distinct elements. -/
theorem endpoint_three (m : ℤ) (hm : 7 ≤ m) :
    ((sums 3 (parent m (m - 1) (3 * m - 4) (7 * m - 11))).card : ℤ) = 11 * m - 12 := by
  let p := m - 1
  let q := 3 * m - 4
  let r := 7 * m - 11
  let B₀ := insert (-p) (block m)
  have hp : -p ∉ block m := by
    simp only [p, block, mem_Icc]
    omega
  have hq : -q ∉ B₀ := by
    simp only [B₀, p, q, block, mem_insert, mem_Icc]
    omega
  have hr : -r ∉ insert (-q) B₀ := by
    simp only [B₀, p, q, r, block, mem_insert, mem_Icc]
    omega

  have htwo : sums 2 B₀ = Icc (-p) (2 * m - 3) := by
    change sums 2 (insert (-p) (block m)) = _
    rw [sums_insert (j := 1) hp, block_two hm, sums_one, block, image_add_icc]
    ext x
    simp only [p, mem_union, mem_Icc]
    omega
  have hthree : sums 3 B₀ = Icc (1 - p) (3 * m - 6) := by
    change sums 3 (insert (-p) (block m)) = _
    rw [sums_insert (j := 2) hp, block_three hm, block_two hm, image_add_icc]
    ext x
    simp only [p, mem_union, mem_Icc]
    omega
  have hthree_q : sums 3 (insert (-q) B₀) = Icc (-q - p) (3 * m - 6) := by
    rw [sums_insert (j := 2) hq, hthree, htwo, image_add_icc]
    ext x
    simp only [p, q, mem_union, mem_Icc]
    omega

  -- Triples using `-r` translate the pairs from `B₀`, the point `-q - p`,
  -- and the interval `-q + block m`. All three pieces lie below the other triples.
  change ((sums 3 (insert (-r) (insert (-q) B₀))).card : ℤ) = _
  rw [sums_insert (j := 2) hr, hthree_q, sums_insert (j := 1) hq, htwo, sums_one]
  simp only [B₀, block, image_union, image_insert, image_add_icc, add_zero]
  rw [card_union_of_disjoint, card_union_of_disjoint, card_insert_of_notMem]
  · simp only [Int.card_Icc, Int.natCast_add, Int.natCast_one, p, q, r]
    omega
  all_goals
    simp only [disjoint_left, mem_union, mem_insert, mem_Icc, p, q, r]
    omega

end Fourfold
