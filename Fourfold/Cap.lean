/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in data/LICENSE.
Authors: Secia Y. Ng
-/
module

public import Fourfold.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Four-fold sums of a block and four extra points

Each extra point splits the restricted sums into those which omit it and a translate
of the sums using one fewer point. Four insertions give the coefficients `1, 4, 6, 4, 1`.
-/

public section

namespace Fourfold

open Finset

private theorem sums_zero (A : Finset ℤ) : sums 0 A = {0} := by
  simp [sums]

/-- The cardinality bound after `r` insertions, obtained by Pascal's recurrence. -/
private def extensionBound (B : Finset ℤ) : ℕ → ℕ → ℕ
  | 0, j => (sums j B).card
  | _ + 1, 0 => 1
  | r + 1, j + 1 => extensionBound B r (j + 1) + extensionBound B r j

private theorem sums_union_card_le (B T : Finset ℤ) (h : Disjoint T B) (j : ℕ) :
    (sums j (T ∪ B)).card ≤ extensionBound B T.card j := by
  induction T using Finset.induction_on generalizing j with
  | empty => simp [extensionBound]
  | @insert t T ht ih =>
    obtain ⟨htB, hTB⟩ := disjoint_insert_left.mp h
    rw [card_insert_of_notMem ht, insert_union]
    cases j with
    | zero => simp [extensionBound, sums_zero]
    | succ j =>
      have ht' : t ∉ T ∪ B := by simp [ht, htB]
      rw [sums_insert ht']
      exact (card_union_le ..).trans <|
        Nat.add_le_add (ih hTB (j + 1)) (card_image_le.trans (ih hTB j))

private theorem block_card_int {m : ℤ} (hm : 7 ≤ m) : ((block m).card : ℤ) = m := by
  rw [block, Int.card_Icc]
  omega

private theorem block_extensionBound {m : ℤ} (hm : 7 ≤ m) :
    (extensionBound (block m) 4 4 : ℤ) = 32 * m - 64 := by
  simp only [extensionBound, Nat.reduceAdd, sums_zero, card_singleton, sums_one, block_two hm,
    block_three hm, block_four hm]
  simp only [block, Int.card_Icc]
  omega

/-- Four extra points beyond a block of length `m` give at most `32 * m - 64` four-fold sums. -/
theorem block_cap {A : Finset ℤ} {m : ℤ} (hm : 7 ≤ m) (hc : (A.card : ℤ) = m + 4)
    (hb : block m ⊆ A) : ((sums 4 A).card : ℤ) ≤ 32 * m - 64 := by
  have hfour : (A \ block m).card = 4 := by
    rw [card_sdiff_of_subset hb]
    have := block_card_int hm
    omega
  have h := sums_union_card_le (block m) (A \ block m) sdiff_disjoint 4
  rw [sdiff_union_of_subset hb, hfour] at h
  have := block_extensionBound hm
  omega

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

/-- Taking each new point one above the sum of the current nonnegative set makes
both parts of every insertion disjoint. -/
private theorem exists_separated_extension (B : Finset ℤ) (hB : ∀ x ∈ B, 0 ≤ x) (r : ℕ) :
    ∃ A : Finset ℤ, B ⊆ A ∧ A.card = B.card + r ∧ (∀ x ∈ A, 0 ≤ x) ∧
      ∀ j, (sums j A).card = extensionBound B r j := by
  induction r with
  | zero => exact ⟨B, Subset.rfl, by simp, hB, fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨A, hBA, hc, hA, hs⟩ := ih
    let t := (∑ x ∈ A, x) + 1
    have hbounds {j : ℕ} {x : ℤ} (hx : x ∈ sums j A) : 0 ≤ x ∧ x < t := by
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
      have hsub := (mem_powersetCard.mp hU).1
      exact ⟨sum_nonneg (fun a ha => hA a (hsub ha)), Int.lt_add_one_iff.mpr
        (sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hA a ha))⟩
    have ht : t ∉ A := fun h => (lt_irrefl t) (hbounds (j := 1) (by rwa [sums_one])).2
    refine ⟨insert t A, hBA.trans (subset_insert _ _), ?_, ?_, ?_⟩
    · simp [card_insert_of_notMem ht, hc, Nat.add_assoc]
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · have := sum_nonneg hA
        dsimp [t]
        omega
      · exact hA _ hx
    · intro j
      cases j with
      | zero => simp [sums_zero, extensionBound]
      | succ j =>
        have hd : Disjoint (sums (j + 1) A) ((sums j A).image (t + ·)) := by
          apply disjoint_left.mpr
          intro s hold hnew
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hnew
          have := (hbounds hold).2
          have := (hbounds hx).1
          omega
        rw [sums_insert ht, card_union_of_disjoint hd,
          card_image_of_injective _ (add_right_injective _), extensionBound, hs, hs]

/-- For every block length `m ≥ 7`, four separated points attain the structural upper bound. -/
theorem block_cap_attained {m : ℤ} (hm : 7 ≤ m) :
    ∃ A : Finset ℤ, (A.card : ℤ) = m + 4 ∧ block m ⊆ A ∧ ((sums 4 A).card : ℤ) = 32 * m - 64 := by
  obtain ⟨A, hBA, hc, _, hs⟩ :=
    exists_separated_extension (block m) (fun _ hx => (mem_Icc.mp hx).1) 4
  have := block_card_int hm
  refine ⟨A, by omega, hBA, ?_⟩
  rw [hs, block_extensionBound hm]

end Fourfold
