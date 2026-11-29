module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Collisions of marked pairs

Equal fiber counts mean that whenever a marked point appears on only one side,
the same index is unmarked on the other side. Cancelling common marked indices
leaves two disjoint sets with equal cardinality and equal sum.
-/

@[expose] public section

open scoped BigOperators

namespace Fourfold

open Finset

/-- The four points with the outer indices `a` and `d` marked. -/
def outerMarked (a b c d : ℕ) : Finset (ℕ × Bool) :=
  {(a, true), (b, false), (c, false), (d, true)}

/-- The four points with the inner indices `b` and `c` marked. -/
def innerMarked (a b c d : ℕ) : Finset (ℕ × Bool) :=
  {(a, false), (b, true), (c, true), (d, false)}

private def markedIndices (U : Finset (ℕ × Bool)) : Finset ℕ :=
  (U.filter fun p => p.2 = true).image Prod.fst

private theorem mem_markedIndices {U : Finset (ℕ × Bool)} {i : ℕ} :
    i ∈ markedIndices U ↔ (i, true) ∈ U := by
  simp only [markedIndices, mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hmark⟩, hi⟩
    exact (Prod.ext hi hmark : p = (i, true)) ▸ hp
  · intro hi
    exact ⟨(i, true), ⟨hi, rfl⟩, rfl⟩

private theorem marked_fst_injOn (U : Finset (ℕ × Bool)) :
    Set.InjOn Prod.fst ((U.filter fun p => p.2 = true) : Set (ℕ × Bool)) := by
  intro p hp q hq h
  exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private theorem card_markedIndices (U : Finset (ℕ × Bool)) :
    (markedIndices U).card = (U.filter fun p => p.2 = true).card :=
  card_image_of_injOn (marked_fst_injOn U)

private theorem sum_markedIndices (U : Finset (ℕ × Bool)) :
    ∑ i ∈ markedIndices U, i = ∑ p ∈ U, if p.2 then p.1 else 0 := by
  rw [markedIndices, sum_image (marked_fst_injOn U), sum_filter]

private theorem card_fiber (U : Finset (ℕ × Bool)) (i : ℕ) :
    (U.filter fun p => p.1 = i).card =
      (if (i, true) ∈ U then 1 else 0) + (if (i, false) ∈ U then 1 else 0) := by
  have hRow : U.filter (fun p => p.1 = i) =
      ({(i, true), (i, false)} : Finset (ℕ × Bool)).filter (· ∈ U) := by
    ext ⟨j, b⟩
    cases b <;> simp [and_comm]
  rw [hRow]
  by_cases ht : (i, true) ∈ U <;> by_cases hf : (i, false) ∈ U <;>
    simp [filter_insert, filter_singleton, ht, hf]

private theorem eq_of_fiber_eq_of_markedIndices_eq {U V : Finset (ℕ × Bool)}
    (hFiber : ∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card)
    (hMarked : markedIndices U = markedIndices V) : U = V := by
  ext ⟨i, b⟩
  have ht : (i, true) ∈ U ↔ (i, true) ∈ V := by
    rw [← mem_markedIndices, ← mem_markedIndices, hMarked]
  cases b with
  | true => exact ht
  | false =>
    have h := hFiber i
    simp only [card_fiber, ht, Nat.add_left_cancel_iff] at h
    by_cases hu : (i, false) ∈ U <;> by_cases hv : (i, false) ∈ V <;> simp_all

private def withMarks (A B : Finset ℕ) : Finset (ℕ × Bool) :=
  (A ×ˢ {true}) ∪ (B ×ˢ {false})

private theorem mem_withMarks_true {A B : Finset ℕ} {i : ℕ} :
    (i, true) ∈ withMarks A B ↔ i ∈ A := by simp [withMarks]

private theorem mem_withMarks_false {A B : Finset ℕ} {i : ℕ} :
    (i, false) ∈ withMarks A B ↔ i ∈ B := by simp [withMarks]

private theorem card_withMarks (A B : Finset ℕ) : (withMarks A B).card = A.card + B.card := by
  have h : Disjoint (A ×ˢ {true}) (B ×ˢ {false}) := disjoint_product.mpr (Or.inr (by simp))
  rw [withMarks, card_union_of_disjoint h]
  simp only [card_product, card_singleton, Nat.mul_one]

private theorem markedIndices_withMarks (A B : Finset ℕ) : markedIndices (withMarks A B) = A := by
  ext i
  rw [mem_markedIndices, mem_withMarks_true]

private theorem withMarks_eq_outer (a b c d : ℕ) :
    withMarks {a, d} {b, c} = outerMarked a b c d := by
  ext ⟨i, t⟩
  cases t <;> simp [mem_withMarks_false, mem_withMarks_true, outerMarked]

private theorem withMarks_eq_inner (a b c d : ℕ) :
    withMarks {b, c} {a, d} = innerMarked a b c d := by
  ext ⟨i, t⟩
  cases t <;> simp [mem_withMarks_false, mem_withMarks_true, innerMarked]

private theorem flipped_subset {U V : Finset (ℕ × Bool)}
    (hFiber : ∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card) :
    withMarks (markedIndices U \ markedIndices V) (markedIndices V \ markedIndices U) ⊆ U := by
  rintro ⟨i, b⟩ h
  cases b with
  | true =>
    simp only [mem_withMarks_true, mem_sdiff, mem_markedIndices] at h
    exact h.1
  | false =>
    simp only [mem_withMarks_false, mem_sdiff, mem_markedIndices] at h
    by_contra hFalse
    have hRow := hFiber i
    simp only [card_fiber, ite_eq_right h.2, ite_eq_left h.1, ite_eq_right hFalse] at hRow
    omega

private theorem card_eq_of_fiber_eq {U V : Finset (ℕ × Bool)}
    (hFiber : ∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card) :
    U.card = V.card := by
  let rows := U.image Prod.fst ∪ V.image Prod.fst
  rw [card_eq_sum_card_fiberwise (t := rows) (s := U)
    (fun _ hp => mem_union_left _ (mem_image_of_mem Prod.fst hp)),
    card_eq_sum_card_fiberwise (t := rows) (s := V)
      (fun _ hp => mem_union_right _ (mem_image_of_mem Prod.fst hp))]
  exact sum_congr rfl fun i _ => hFiber i

private theorem eq_pair_of_card_two {A : Finset ℕ} (hA : A.card = 2) :
    ∃ a b, a < b ∧ A = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hA
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, b, hab, rfl⟩
  · exact ⟨b, a, hba, pair_comm _ _⟩

/-- Equal fiber counts, marked counts, and marked index sums classify all collisions
among sets of cardinality at most four. -/
theorem pair_collision {U V : Finset (ℕ × Bool)} (hU : U.card ≤ 4)
    (hFiber : ∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card)
    (hMarked : (U.filter fun p => p.2 = true).card = (V.filter fun p => p.2 = true).card)
    (hSum : ∑ p ∈ U, (if p.2 then p.1 else 0) = ∑ p ∈ V, if p.2 then p.1 else 0) :
    U = V ∨ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a + d = b + c ∧
      ((U = outerMarked a b c d ∧ V = innerMarked a b c d) ∨
        (U = innerMarked a b c d ∧ V = outerMarked a b c d)) := by
  by_cases hEq : U = V
  · exact Or.inl hEq
  let A := markedIndices U \ markedIndices V
  let B := markedIndices V \ markedIndices U
  have hCard : A.card = B.card := card_sdiff_eq_card_sdiff_iff.mpr (by
    simpa only [card_markedIndices] using hMarked)
  have hDiffSum : ∑ i ∈ A, i = ∑ i ∈ B, i := sum_sdiff_eq_sum_sdiff_iff.mpr (by
    simpa only [sum_markedIndices] using hSum)
  have hDisj : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  -- Empty differences force equality. One marked index on each side cannot have equal sums.
  have hTwo : 2 ≤ A.card := by
    by_contra! hSmall
    rcases (show A.card = 0 ∨ A.card = 1 by omega) with hZero | hOne
    · apply hEq (eq_of_fiber_eq_of_markedIndices_eq hFiber _)
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (hCard.symm.trans hZero)))
    · obtain ⟨a, ha⟩ := card_eq_one.mp hOne
      obtain ⟨b, hb⟩ := card_eq_one.mp (hCard.symm.trans hOne)
      rw [ha, hb, sum_singleton, sum_singleton] at hDiffSum
      subst b
      exact disjoint_left.mp hDisj (show a ∈ A by simp [ha]) (show a ∈ B by simp [hb])
  have hSubset := flipped_subset hFiber
  have hSubset' := flipped_subset (fun i => (hFiber i).symm)
  have hBound : A.card + B.card ≤ U.card := by
    rw [← card_withMarks]
    exact card_le_card hSubset
  have hA : A.card = 2 := by omega
  have hB : B.card = 2 := hCard.symm.trans hA
  have hV : V.card ≤ 4 := (card_eq_of_fiber_eq hFiber).symm.le.trans hU
  have hEqU : U = withMarks A B := (eq_of_subset_of_card_le hSubset (by
    rw [card_withMarks, hA, hB]
    exact hU)).symm
  have hEqV : V = withMarks B A := (eq_of_subset_of_card_le hSubset' (by
    rw [card_withMarks, hB, hA]
    exact hV)).symm
  -- Sort the two pairs. The pair with the smaller minimum has the larger maximum.
  obtain ⟨a, d, had, ha⟩ := eq_pair_of_card_two hA
  obtain ⟨b, c, hbc, hb⟩ := eq_pair_of_card_two hB
  rw [ha, hb] at hDisj hDiffSum hEqU hEqV
  have hab : a ≠ b := by
    intro h
    subst b
    exact disjoint_left.mp hDisj (mem_insert_self a {d}) (mem_insert_self a {c})
  have hAdd : a + d = b + c := by simpa [sum_insert, had.ne, hbc.ne] using hDiffSum
  refine Or.inr ?_
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, b, c, d, hab, hbc, by omega, hAdd,
      Or.inl ⟨hEqU.trans (withMarks_eq_outer ..), hEqV.trans (withMarks_eq_inner ..)⟩⟩
  · exact ⟨b, a, d, c, hba, had, by omega, hAdd.symm,
      Or.inr ⟨hEqU.trans (withMarks_eq_inner ..), hEqV.trans (withMarks_eq_outer ..)⟩⟩

/-- Marking the outer or inner pair gives the same invariants when their sums agree. -/
theorem pair_collision_converse {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hSum : a + d = b + c) :
    let U := outerMarked a b c d
    let V := innerMarked a b c d
    (∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card) ∧
    (U.filter fun p => p.2 = true).card = (V.filter fun p => p.2 = true).card ∧
    (∑ p ∈ U, if p.2 then p.1 else 0) = ∑ p ∈ V, if p.2 then p.1 else 0 := by
  have had : a ≠ d := (hab.trans (hbc.trans hcd)).ne
  dsimp only
  rw [← withMarks_eq_outer, ← withMarks_eq_inner]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [card_fiber, mem_withMarks_true, mem_withMarks_false, Nat.add_comm]
  · simp only [← card_markedIndices, markedIndices_withMarks, card_pair had, card_pair hbc.ne]
  · simpa [← sum_markedIndices, markedIndices_withMarks, sum_insert, had, hbc.ne] using hSum

/-- The invariants agree exactly for equal sets and the two orientations of the four-point pattern. -/
theorem pair_collision_iff {U V : Finset (ℕ × Bool)} (hU : U.card ≤ 4) :
    ((∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card) ∧
      (U.filter fun p => p.2 = true).card = (V.filter fun p => p.2 = true).card ∧
      (∑ p ∈ U, if p.2 then p.1 else 0) = ∑ p ∈ V, if p.2 then p.1 else 0) ↔
    U = V ∨ ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ a + d = b + c ∧
      ((U = outerMarked a b c d ∧ V = innerMarked a b c d) ∨
        (U = innerMarked a b c d ∧ V = outerMarked a b c d)) := by
  constructor
  · rintro ⟨hFiber, hMarked, hSum⟩
    exact pair_collision hU hFiber hMarked hSum
  · rintro (rfl | ⟨a, b, c, d, hab, hbc, hcd, hSum, h | h⟩)
    · exact ⟨fun _ => rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact pair_collision_converse hab hbc hcd hSum
    · obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hf, hm, hs⟩ := pair_collision_converse hab hbc hcd hSum
      exact ⟨fun i => (hf i).symm, hm.symm, hs.symm⟩

/-- The invariants determine every set of cardinality at most three. -/
theorem pair_collision_eq_of_card_le_three {U V : Finset (ℕ × Bool)} (hU : U.card ≤ 3)
    (hFiber : ∀ i, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card)
    (hMarked : (U.filter fun p => p.2 = true).card = (V.filter fun p => p.2 = true).card)
    (hSum : ∑ p ∈ U, (if p.2 then p.1 else 0) = ∑ p ∈ V, if p.2 then p.1 else 0) : U = V := by
  rcases pair_collision (hU.trans (by decide)) hFiber hMarked hSum with
    h | ⟨a, b, c, d, hab, hbc, hcd, _, h | h⟩
  · exact h
  · rw [h.1, ← withMarks_eq_outer, card_withMarks, card_pair (hab.trans (hbc.trans hcd)).ne,
      card_pair hbc.ne] at hU
    omega
  · rw [h.1, ← withMarks_eq_inner, card_withMarks, card_pair (hab.trans (hbc.trans hcd)).ne,
      card_pair hbc.ne] at hU
    omega

end Fourfold
