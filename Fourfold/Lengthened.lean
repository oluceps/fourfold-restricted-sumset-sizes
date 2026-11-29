module

public import Fourfold.LengthenedSums

/-!
# Exact right-extension spectrum of the lengthened observed parent
-/

public section

namespace Fourfold

open Finset

/-- The interval contributes `n - 7` points and the two fringes contribute seven. -/
theorem lengthenedParent_card {n : ℤ} (hn : 24 ≤ n) : ((lengthenedParent n).card : ℤ) = n := by
  simp (disch := (simp only [mem_insert, mem_Icc]; omega)) only
    [lengthenedParent, card_insert_of_notMem, Int.card_Icc, Nat.cast_add, Nat.cast_one]
  omega

/-- The rightmost point of the observed parent is `n + 24`. -/
theorem lengthenedParent_right_iff {n u : ℤ} (hn : 24 ≤ n) :
    (∀ x ∈ lengthenedParent n, x < u) ↔ n + 24 < u := by
  constructor
  · exact fun h => h _ (mem_insert_self _ _)
  · intro hu x hx
    simp only [lengthenedParent, mem_insert, mem_Icc] at hx
    omega

/-- Sizes of the dense interval and upper fringe together, for triples and four-sums. -/
theorem lengthened_sumset_cards {n : ℤ} (hn : 24 ≤ n) :
    ((sums 3 (lengthenedParent n)).card : ℤ) = 3 * n + 43 ∧
    ((sums 4 (lengthenedParent n)).card : ℤ) = 4 * n + 41 := by
  obtain ⟨hY, hX⟩ := lengthened_sumsets hn
  rw [hY, hX]
  constructor <;>
    rw [card_union_of_disjoint (by simp only [disjoint_left, mem_Icc, mem_insert, mem_singleton]; omega)]
  all_goals
    simp (disch := (simp only [mem_insert, mem_singleton]; omega)) only
      [card_insert_of_notMem, card_singleton, Int.card_Icc, Nat.cast_add, Nat.cast_one]
    omega

/-- A strict cutoff on a set of integers admits at most one new value per step. -/
private theorem cutoff_intermediate (X : Finset ℤ) {a b t : ℤ} (hab : a ≤ b)
    (hl : ((X.filter (· < a)).card : ℤ) ≤ t) (hh : t ≤ (X.filter (· < b)).card) :
    ∃ c ≥ a, ((X.filter (· < c)).card : ℤ) = t := by
  induction b, hab using Int.leInduction with
  | base => exact ⟨a, le_rfl, le_antisymm hl hh⟩
  | succ b hab ih =>
    by_cases ht : t ≤ (X.filter (· < b)).card
    · exact ih ht
    · have step : (X.filter (· < b + 1)).card ≤ (X.filter (· < b)).card + 1 := by
        refine (card_le_card (t := insert b (X.filter (· < b))) ?_).trans (card_insert_le _ _)
        intro x hx
        obtain ⟨hX, hlt⟩ := mem_filter.mp hx
        simp only [mem_insert, mem_filter, hX, true_and]
        omega
      exact ⟨b + 1, by omega, by omega⟩

/-- A right extension of the explicit `n`-point parent has `t` distinct four-sums for
some shift exactly when `4*n+50 ≤ t ≤ 7*n+84`. -/
theorem lengthened_right_extension_spectrum {n t : ℤ} (hn : 24 ≤ n) :
    (∃ u : ℤ, n + 24 < u ∧ ((sums 4 (insert u (lengthenedParent n))).card : ℤ) = t) ↔
      4 * n + 50 ≤ t ∧ t ≤ 7 * n + 84 := by
  let X := sums 4 (lengthenedParent n)
  let Y := sums 3 (lengthenedParent n)
  obtain ⟨hY, hX⟩ := lengthened_sumsets hn
  obtain ⟨cardY, cardX⟩ := lengthened_sumset_cards hn
  change (Y.card : ℤ) = _ at cardY
  change (X.card : ℤ) = _ at cardX
  have size (u : ℤ) (hu : n + 24 < u) :
      ((sums 4 (insert u (lengthenedParent n))).card : ℤ) =
        ((X \ Y.image (u + ·)).card : ℤ) + Y.card := by
    have hfresh : u ∉ lengthenedParent n := fun h =>
      (lt_irrefl u) ((lengthenedParent_right_iff hn).2 hu u h)
    rw [sums_insert (j := 3) hfresh]
    change ((X ∪ Y.image (u + ·)).card : ℤ) = _
    rw [← card_sdiff_add_card, Nat.cast_add, card_image_of_injective _ (add_right_injective u)]
  -- At the first shift the untranslated maximum survives as well as the lower interval.
  have first : X \ Y.image ((n + 25) + ·) = insert (4*n+83) (Icc 39 (n + 44)) := by
    ext x
    simp only [mem_sdiff, mem_image_add_left_iff, X, Y, hX, hY, mem_union, mem_insert,
      mem_singleton, mem_Icc]
    omega
  -- From the next shift on, the translated interval reaches the largest old four-sum.
  have cutoff (u : ℤ) (hu : n + 26 ≤ u) : X \ Y.image (u + ·) = X.filter (· < u + 20) := by
    ext x
    simp only [mem_sdiff, mem_image_add_left_iff, mem_filter, X, Y, hX, hY, mem_union, mem_insert,
      mem_singleton, mem_Icc]
    omega
  have start : ((X.filter (· < n + 46)).card : ℤ) = n + 7 := by
    have eq : X.filter (· < n + 46) = Icc 39 (n + 45) := by
      ext x
      simp only [X, hX, mem_filter, mem_union, mem_insert, mem_singleton, mem_Icc]
      omega
    rw [eq, Int.card_Icc]
    omega
  have stop : X.filter (· < 4*n+84) = X := by
    apply filter_eq_self.mpr
    intro x hx
    simp only [X, hX, mem_union, mem_insert, mem_singleton, mem_Icc] at hx
    omega
  constructor
  · rintro ⟨u, hu, ht⟩
    rw [size u hu] at ht
    by_cases hu₁ : u = n + 25
    · subst u
      rw [first, card_insert_of_notMem (by simp only [mem_Icc]; omega), Int.card_Icc] at ht
      omega
    · rw [cutoff u (by omega)] at ht
      have lower : X.filter (· < n + 46) ⊆ X.filter (· < u + 20) := by
        intro x hx
        obtain ⟨hx, hlt⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, by omega⟩
      have := card_le_card lower
      have := card_filter_le X (· < u + 20)
      omega
  · rintro ⟨hl, hh⟩
    obtain ⟨c, hc, ht⟩ := cutoff_intermediate X (a := n + 46) (b := 4*n+84)
      (t := t - Y.card) (by omega) (by omega) (by rw [stop]; omega)
    refine ⟨c - 20, by omega, ?_⟩
    rw [size _ (by omega), cutoff _ (by omega), sub_add_cancel, ht]
    omega

end Fourfold
