module

public import Fourfold.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Padding restricted sumsets

Choosing `i` of the `b` new points leaves `j - i` points to choose from the base.
The resulting binomial convolution bounds every union. For a nonnegative base,
choosing each new point above the sum of all previous points attains the bound
simultaneously at every order.
-/

public section

namespace Fourfold

open Finset

/-- Binomial convolution of a base spectrum `f` with the choices among `r` new points. -/
@[expose] def profile (r : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (j + 1), (r.choose i : ℤ) * f (j - i)

@[simp] theorem profile_zero (f : ℕ → ℤ) (j : ℕ) : profile 0 f j = f j := by
  rw [profile, sum_range_succ']
  simp

@[simp] theorem profile_order_zero (r : ℕ) (f : ℕ → ℤ) : profile r f 0 = f 0 := by
  simp [profile]

/-- Pascal's recurrence for one additional point. -/
theorem profile_succ_succ (r : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    profile (r + 1) f (j + 1) = profile r f (j + 1) + profile r f j := by
  have split (n : ℕ) : profile n f (j + 1) =
      (∑ i ∈ range (j + 1), (n.choose (i + 1) : ℤ) * f (j - i)) + f (j + 1) := by
    rw [profile, sum_range_succ']
    simp
  rw [split, split]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, profile]
  ac_rfl

private theorem card_sums_zero (A : Finset ℤ) : (sums 0 A).card = 1 := by
  simp [sums]

/-- A union with `T` has at most the binomially weighted base spectrum at every order. -/
theorem card_union_le_profile (A T : Finset ℤ) (j : ℕ) :
    ((sums j (A ∪ T)).card : ℤ) ≤ profile T.card (fun k => (sums k A).card) j := by
  induction T using Finset.induction_on generalizing j with
  | empty => simp
  | @insert t T ht ih =>
    rw [card_insert_of_notMem ht, union_insert]
    cases j with
    | zero => simp [card_sums_zero]
    | succ j =>
      rw [profile_succ_succ]
      apply le_trans _ (add_le_add (ih (j + 1)) (ih j))
      by_cases h : t ∈ A ∪ T
      · simp [insert_eq_of_mem h]
      · rw [sums_insert h, ← Nat.cast_add]
        exact Int.ofNat_le.mpr ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

/-- A point above the total sum separates old sums from all sums containing it. -/
private theorem exists_separated_point (A : Finset ℤ) (hA : ∀ x ∈ A, 0 ≤ x) :
    ∃ t : ℤ, t ∉ A ∧ 0 ≤ t ∧
      ∀ j, Disjoint (sums (j + 1) A) ((sums j A).image (t + ·)) := by
  let t := (∑ x ∈ A, x) + 1
  have bounds {j : ℕ} {x : ℤ} (hx : x ∈ sums j A) : 0 ≤ x ∧ x < t := by
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
    have hsub := (mem_powersetCard.mp hU).1
    exact ⟨sum_nonneg (fun a ha => hA a (hsub ha)), Int.lt_add_one_iff.mpr
      (sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hA a ha))⟩
  refine ⟨t, fun ht => (lt_irrefl t) (bounds (j := 1) (by rwa [sums_one])).2, ?_, ?_⟩
  · exact add_nonneg (sum_nonneg hA) zero_le_one
  · intro j
    apply disjoint_left.mpr
    intro s hs hnew
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hnew
    exact (not_lt_of_ge (le_add_of_nonneg_right (bounds hx).1)) (bounds hs).2

/-- One nonnegative extension attains the binomial profile at every order. -/
theorem exists_padded_profile (A : Finset ℤ) (hA : ∀ x ∈ A, 0 ≤ x) (b : ℕ) :
    ∃ C : Finset ℤ, A ⊆ C ∧ C.card = A.card + b ∧ (∀ x ∈ C, 0 ≤ x) ∧
      ∀ j, ((sums j C).card : ℤ) = profile b (fun k => (sums k A).card) j := by
  induction b with
  | zero => exact ⟨A, Subset.rfl, by simp, hA, by simp⟩
  | succ b ih =>
    obtain ⟨C, hAC, hc, hC, hs⟩ := ih
    obtain ⟨t, ht, ht₀, hd⟩ := exists_separated_point C hC
    refine ⟨insert t C, hAC.trans (subset_insert _ _), ?_, ?_, ?_⟩
    · simp [card_insert_of_notMem ht, hc, Nat.add_assoc]
    · simpa only [forall_mem_insert] using And.intro ht₀ hC
    · intro j
      cases j with
      | zero => simp [card_sums_zero]
      | succ j =>
        rw [sums_insert ht, card_union_of_disjoint (hd j),
          card_image_of_injective _ (add_right_injective t), Nat.cast_add,
          profile_succ_succ, hs, hs]

/-- The order-four profile in terms of the base set and its restricted sumsets. -/
theorem profile_four (A : Finset ℤ) (b : ℕ) :
    profile b (fun k => (sums k A).card) 4 =
      ((sums 4 A).card : ℤ) + (b : ℤ) * (sums 3 A).card +
      (b.choose 2 : ℤ) * (sums 2 A).card + (b.choose 3 : ℤ) * A.card + (b.choose 4 : ℤ) := by
  simp [profile, sum_range_succ, sums_one, card_sums_zero]

/-- Adding any finite set gives the order-four binomial upper bound. -/
theorem card_union_le_weighted (A T : Finset ℤ) :
    ((sums 4 (A ∪ T)).card : ℤ) ≤
      ((sums 4 A).card : ℤ) + (T.card : ℤ) * (sums 3 A).card +
      (T.card.choose 2 : ℤ) * (sums 2 A).card + (T.card.choose 3 : ℤ) * A.card +
      (T.card.choose 4 : ℤ) := by
  rw [← profile_four]
  exact card_union_le_profile A T 4

/-- Adding `b` separated points to a nonnegative base attains the order-four upper bound. -/
theorem exists_padded (A : Finset ℤ) (hA : ∀ x ∈ A, 0 ≤ x) (b : ℕ) :
    ∃ C : Finset ℤ, A ⊆ C ∧ C.card = A.card + b ∧
      ((sums 4 C).card : ℤ) = ((sums 4 A).card : ℤ) + (b : ℤ) * (sums 3 A).card +
        (b.choose 2 : ℤ) * (sums 2 A).card + (b.choose 3 : ℤ) * A.card + (b.choose 4 : ℤ) := by
  obtain ⟨C, hAC, hc, _, hs⟩ := exists_padded_profile A hA b
  exact ⟨C, hAC, hc, (hs 4).trans (profile_four A b)⟩

end Fourfold
