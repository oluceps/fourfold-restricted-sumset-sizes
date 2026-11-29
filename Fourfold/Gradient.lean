module

public import Fourfold.Basic

/-!
# Moving one point beyond a block

Moving the extra point from `v` to `v + 1` can add at most one sum of each
order from two through four. The corresponding weights add up to seven.
-/

@[expose] public section

namespace Fourfold

open Finset

/-- The weighted total of the four restricted sumset cardinalities. -/
def taggedTotal (B : Finset ℤ) : ℤ :=
  ((sums 4 B).card : ℤ) + 3 * ((sums 3 B).card : ℤ) + 3 * ((sums 2 B).card : ℤ) + B.card

private theorem card_interval_union {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hbd : b ≤ d) :
    ((Icc a b ∪ Icc c d).card : ℤ) = b - a + 1 + min (d - c + 1) (d - b) := by
  have htail : Icc c d \ Icc a b = Icc (max c (b + 1)) d := by
    ext x
    simp only [mem_sdiff, mem_Icc, max_le_iff]
    omega
  rw [union_comm, ← card_sdiff_add_card, htail, Nat.cast_add, Int.card_Icc, Int.card_Icc]
  omega

/-- Each minimum counts translated sums above the old interval, capped by the
cardinality of the entire translated interval. -/
theorem taggedTotal_block_formula {m v : ℤ} (hm : 7 ≤ m) (hv : m ≤ v) :
    taggedTotal (insert v (block m)) = 20 * m - 47 + min (3*m - 8) (v - m + 4) +
      3 * min (2*m - 3) (v - m + 3) + 3 * min m (v - m + 2) := by
  have hfresh : v ∉ block m := by simp only [block, mem_Icc]; omega
  rw [taggedTotal, sums_insert (j := 3) hfresh, sums_insert (j := 2) hfresh,
    sums_insert (j := 1) hfresh, card_insert_of_notMem hfresh]
  simp only [Nat.reduceAdd, block_four hm, block_three hm, block_two hm, sums_one]
  simp only [block, image_add_icc, Nat.cast_add, Nat.cast_one]
  rw [card_interval_union (by omega) (by omega) (by omega) (by omega),
    card_interval_union (by omega) (by omega) (by omega) (by omega),
    card_interval_union (by omega) (by omega) (by omega) (by omega), Int.card_Icc]
  omega

/-- At `v = m`, the enlarged set is a consecutive block of length `m + 1`. -/
theorem taggedTotal_block_start {m : ℤ} (hm : 7 ≤ m) :
    taggedTotal (insert m (block m)) = 20 * m - 28 := by
  rw [taggedTotal_block_formula hm le_rfl]
  omega

/-- At the upper endpoint all three translated intervals are disjoint from their old rows. -/
theorem taggedTotal_block_end {m : ℤ} (hm : 7 ≤ m) :
    taggedTotal (insert (4*m - 9) (block m)) = 32 * m - 64 := by
  rw [taggedTotal_block_formula hm (by omega)]
  omega

/-- Increasing the extra point by one increases the weighted total by at most seven. -/
theorem taggedTotal_block_step {m v : ℤ} (hm : 7 ≤ m) (hv : m ≤ v) (_hend : v < 4*m - 9) :
    taggedTotal (insert (v + 1) (block m)) ≤ taggedTotal (insert v (block m)) + 7 := by
  rw [taggedTotal_block_formula hm (show m ≤ v + 1 by omega), taggedTotal_block_formula hm hv]
  have step (c i : ℤ) : min c (v + 1 - m + i) ≤ min c (v - m + i) + 1 := by omega
  have := step (3*m - 8) 4
  have := step (2*m - 3) 3
  have := step m 2
  omega

/-- Offsets from zero through seven cover every integer from seven below the
first total through the final total. -/
theorem taggedTotal_block_bridge {m t : ℤ} (hm : 7 ≤ m) (hlo : 20*m - 35 ≤ t)
    (hhi : t ≤ 32*m - 64) :
    ∃ v d : ℤ, m ≤ v ∧ v ≤ 4*m - 9 ∧ 0 ≤ d ∧ d ≤ 7 ∧
      taggedTotal (insert v (block m)) - d = t := by
  let T (v : ℤ) := taggedTotal (insert v (block m))
  have cover (w : ℤ) (hmw : m ≤ w) (hw : w ≤ 4*m - 9) (ht : t ≤ T w) :
      ∃ v d : ℤ, m ≤ v ∧ v ≤ w ∧ 0 ≤ d ∧ d ≤ 7 ∧ T v - d = t := by
    induction w, hmw using Int.leInduction with
    | base =>
      have hstart : T m = 20*m - 28 := taggedTotal_block_start hm
      exact ⟨m, T m - t, le_rfl, le_rfl, by omega, by omega, by omega⟩
    | succ w hmw ih =>
      by_cases hprev : t ≤ T w
      · obtain ⟨v, d, hv, hvw, hd, hd', he⟩ := ih (by omega) hprev
        exact ⟨v, d, hv, by omega, hd, hd', he⟩
      · have hstep : T (w + 1) ≤ T w + 7 := taggedTotal_block_step hm hmw (by omega)
        exact ⟨w + 1, T (w + 1) - t, by omega, le_rfl, by omega, by omega, by omega⟩
  exact cover (4*m - 9) (by omega) le_rfl (by simpa only [T, taggedTotal_block_end hm] using hhi)

end Fourfold
