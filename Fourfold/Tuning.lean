module

public import Fourfold.Basic

public section

namespace Fourfold

open Finset

/-- A bounded nonnegative shift realizes each of the eight collision counts between
pair sums and translated triple sums of the block with `v` adjoined. -/
theorem tuning (m v d : ℤ) (hm : 7 ≤ m) (hv : m ≤ v) (hvhi : v ≤ 4 * m - 9)
    (hd0 : 0 ≤ d) (hd7 : d ≤ 7) :
    ∃ s : ℤ, 0 ≤ s ∧ s ≤ 8 * (4 * m) ∧
      (((sums 2 (insert v (block m))) ∩ (sums 3 (insert v (block m))).image (s + ·)).card : ℤ) = d := by
  let X := v + m - 1
  let s := X - 2 - d
  have hfresh : v ∉ block m := by
    simp only [block, mem_Icc]
    omega
  -- The least translated triple sum is `s + 3 = X - d + 1`.
  have hoverlap : sums 2 (insert v (block m)) ∩ (sums 3 (insert v (block m))).image (s + ·) =
      Icc (X - d + 1) X := by
    rw [sums_insert (j := 1) hfresh, sums_insert (j := 2) hfresh, sums_one, block_two hm,
      block_three hm]
    ext x
    simp only [block, image_union, image_add_icc, mem_inter, mem_union, mem_Icc, s, X]
    omega
  refine ⟨s, by dsimp [s, X]; omega, by dsimp [s, X]; omega, ?_⟩
  rw [hoverlap, Int.card_Icc]
  omega

end Fourfold
