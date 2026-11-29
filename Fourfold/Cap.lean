/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in data/LICENSE.
Authors: Secia Y. Ng
-/
module

public import Fourfold.Padding
public import Fourfold.Weighted

/-!
# Four-fold sums of a block and four extra points

Each extra point splits the restricted sums into those which omit it and a translate
of the sums using one fewer point. Four insertions give the coefficients `1, 4, 6, 4, 1`.
-/

public section

namespace Fourfold

open Finset

private theorem block_card_int {m : ℤ} (hm : 7 ≤ m) : ((block m).card : ℤ) = m := by
  rw [block, Int.card_Icc]
  omega

/-- Grouping by the points outside the block bounds the count by its weighted profile. -/
theorem weight_bound_of_block {A : Finset ℤ} {m : ℤ} {r : ℕ} (hm : 0 ≤ m)
    (hc : (A.card : ℤ) = m + r) (hb : block m ⊆ A) :
    ((sums 4 A).card : ℤ) ≤ weight r (block m) := by
  have hr : (A \ block m).card = r := by
    rw [card_sdiff_of_subset hb, block, Int.card_Icc]
    omega
  have h := card_union_le_weighted (block m) (A \ block m)
  rwa [union_comm, sdiff_union_of_subset hb, hr] at h

/-- The weighted bound in polynomial form for a long block. -/
theorem cap_of_block {A : Finset ℤ} {m : ℤ} {r : ℕ} (hm : 7 ≤ m)
    (hc : (A.card : ℤ) = m+r) (hb : block m ⊆ A) : ((sums 4 A).card : ℤ) ≤ cap r m :=
  (weight_bound_of_block (by omega) hc hb).trans_eq (weight_block r hm)

theorem cap_four (m : ℤ) : cap 4 m = 32*m-64 := by
  simp only [cap, show (4 : ℕ).choose 2 = 6 by decide, show (4 : ℕ).choose 3 = 4 by decide,
    show (4 : ℕ).choose 4 = 1 by decide, Nat.cast_ofNat, Nat.cast_one]
  omega

/-- Four extra points beyond a block of length $m$ give at most $32m−64$ sums. -/
theorem block_cap {A : Finset ℤ} {m : ℤ} (hm : 7 ≤ m) (hc : (A.card : ℤ) = m + 4)
    (hb : block m ⊆ A) : ((sums 4 A).card : ℤ) ≤ 32 * m - 64 := by
  simpa only [cap_four] using cap_of_block (r := 4) hm hc hb

/-- Eleven points containing the block from `0` through `6` give at most `160` four-fold sums. -/
theorem block_cap_eleven {A : Finset ℤ} (hc : A.card = 11) (hb : Icc (0 : ℤ) 6 ⊆ A) :
    (sums 4 A).card ≤ 160 := by
  have h := block_cap (m := 7) (by decide) (by omega) hb
  omega

private theorem card_sums_translate (A : Finset ℤ) (j : ℕ) (t : ℤ) :
    (sums j (A.image (t + ·))).card = (sums j A).card := by
  rw [sums_image_add_left, card_image_of_injective _ (add_right_injective _)]

/-- The same upper bound holds for a block starting at any integer `a`. -/
theorem block_cap_translate {A : Finset ℤ} {m a : ℤ} (hm : 7 ≤ m) (hc : (A.card : ℤ) = m + 4)
    (hb : Icc a (a + m - 1) ⊆ A) : ((sums 4 A).card : ℤ) ≤ 32 * m - 64 := by
  rw [← card_sums_translate A 4 (-a)]
  apply block_cap hm
  · rwa [card_image_of_injective _ (add_right_injective _)]
  · intro x hx
    obtain ⟨hx₀, hxm⟩ := mem_Icc.mp hx
    exact mem_image.mpr ⟨a + x, hb (mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩

/-- For every block length $m ≥ 7$, four separated points attain the structural upper bound. -/
theorem block_cap_attained {m : ℤ} (hm : 7 ≤ m) :
    ∃ A : Finset ℤ, (A.card : ℤ) = m + 4 ∧ block m ⊆ A ∧ ((sums 4 A).card : ℤ) = 32 * m - 64 := by
  obtain ⟨A, hBA, hc, hs⟩ := exists_padded (block m) (fun _ hx => (mem_Icc.mp hx).1) 4
  have := block_card_int hm
  exact ⟨A, by omega, hBA, hs.trans ((weight_block 4 hm).trans (cap_four m))⟩

end Fourfold
