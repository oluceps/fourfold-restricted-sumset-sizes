/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in data/LICENSE.
Authors: Secia Y. Ng
-/
module

public import Fourfold.Basic
public import Mathlib.Data.Finset.Max

public section

namespace Fourfold

open scoped BigOperators

private theorem sums_four_insert_max (A : Finset ℤ) {t : ℤ} (hA : 4 ≤ A.card)
    (ht : ∀ x ∈ A, x < t) : (sums 4 A).card + 4 ≤ (sums 4 (insert t A)).card := by
  have hne : (sums 4 A).Nonempty := (Finset.powersetCard_nonempty.mpr hA).image _
  let s := (sums 4 A).max' hne
  have hs : s ∈ sums 4 A := Finset.max'_mem _ _
  obtain ⟨U, hU, hsum⟩ := Finset.mem_image.mp hs
  change (∑ a ∈ U, a) = s at hsum
  obtain ⟨hUA, hcard⟩ := Finset.mem_powersetCard.mp hU
  let T := U.image (fun x => t + s - x)
  have htA : t ∉ A := fun h => (lt_irrefl t) (ht t h)
  have hcardT : T.card = 4 := by
    have hinj : Function.Injective (fun x : ℤ => t + s - x) := by
      intro x y h
      change t + s - x = t + s - y at h
      omega
    exact (Finset.card_image_of_injective U hinj).trans hcard
  have habove {y : ℤ} (hy : y ∈ T) : s < y := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := ht x (hUA hx)
    omega
  have hdisjoint : Disjoint (sums 4 A) T := Finset.disjoint_left.mpr fun y hy hyT =>
    (not_lt_of_ge (Finset.le_max' _ _ hy)) (habove hyT)
  have hsub : (sums 4 A ∪ T) ⊆ sums 4 (insert t A) := by
    rw [sums_insert (j := 3) htA]
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact Finset.mem_union_left _ h
    · apply Finset.mem_union_right
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨∑ a ∈ U.erase x, a, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        have hc : (U.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hcard]
        exact ⟨U.erase x, Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hUA, hc⟩, rfl⟩
      · have h := Finset.sum_erase_add (s := U) (fun a => a) hx
        change (∑ a ∈ U.erase x, a) + x = ∑ a ∈ U, a at h
        rw [hsum] at h
        change t + (∑ a ∈ U.erase x, a) = t + s - x
        omega
  simpa [Finset.card_union_of_disjoint hdisjoint, hcardT] using Finset.card_le_card hsub

/-- A set of at least four integers has at least `4 * A.card - 15` restricted four-fold sums.
The proof inserts the elements in increasing order; each new maximum gives four new sums
by replacing the members of a maximizing four-element subset. -/
theorem sums_four_lower_bound (A : Finset ℤ) (hA : 4 ≤ A.card) :
    4 * A.card - 15 ≤ (sums 4 A).card := by
  induction A using Finset.induction_on_max with
  | empty => simp at hA
  | insert t A ht ih =>
    have htA : t ∉ A := fun h => (lt_irrefl t) (ht t h)
    rw [Finset.card_insert_of_notMem htA] at hA ⊢
    by_cases h : 4 ≤ A.card
    · have hstep := sums_four_insert_max A h ht
      have hprev := ih h
      omega
    · have hcard : (insert t A).card = 4 := by rw [Finset.card_insert_of_notMem htA]; omega
      have hne : (sums 4 (insert t A)).Nonempty :=
        (Finset.powersetCard_nonempty.mpr (by omega)).image _
      have hpos := Finset.card_pos.mpr hne
      omega

end Fourfold
