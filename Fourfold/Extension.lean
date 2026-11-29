module

public import Fourfold.Basic

/-!
# Right extensions of the three-negative-point parent

When the old four-sums fill an interval, the new sums above that interval are
counted by a threshold on the old triple sums. Lowering the threshold by one
admits at most one new value.
-/

public section

namespace Fourfold

open Finset

private theorem card_interval_union_image {Y : Finset ℤ} {l h u : ℤ}
    (hl : ∀ y ∈ Y, l ≤ u + y) :
    (Icc l h ∪ Y.image (u + ·)).card = (Icc l h).card + (Y.filter (h - u < ·)).card := by
  have hdiff : Y.image (u + ·) \ Icc l h = (Y.filter (h - u < ·)).image (u + ·) := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hout⟩
      have := hl y hy
      exact ⟨y, ⟨hy, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hy, habove⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by omega⟩
  rw [union_comm, ← card_sdiff_add_card, hdiff, card_image_of_injective _ (add_right_injective u),
    add_comm]

private theorem threshold_card_step (Y : Finset ℤ) (b : ℤ) :
    (Y.filter (b - 1 < ·)).card ≤ (Y.filter (b < ·)).card + 1 := by
  refine (card_le_card (t := insert b (Y.filter (b < ·))) ?_).trans (card_insert_le _ _)
  intro y hy
  obtain ⟨hyY, hyb⟩ := mem_filter.mp hy
  simp only [mem_insert, mem_filter, hyY, true_and]
  omega

private theorem threshold_card_intermediate (Y : Finset ℤ) {a b k : ℤ} (hba : b ≤ a)
    (hstart : ((Y.filter (a < ·)).card : ℤ) ≤ k) (hend : k ≤ (Y.filter (b < ·)).card) :
    ∃ c ≤ a, ((Y.filter (c < ·)).card : ℤ) = k := by
  induction b, hba using Int.leInductionDown with
  | base => exact ⟨a, le_rfl, le_antisymm hstart hend⟩
  | pred b hba ih =>
    by_cases hk : k ≤ (Y.filter (b < ·)).card
    · exact ih hk
    · have := threshold_card_step Y b
      exact ⟨b - 1, by omega, by omega⟩

/-- Bounds on every triple sum of the parent, including sums using negative points. -/
theorem parent_three_bounds {m p q r y : ℤ} (hm : 7 ≤ m) (hp : 0 < p) (hpq : p < q)
    (hqr : q < r) (hy : y ∈ sums 3 (parent m p q r)) :
    -p - q - r ≤ y ∧ y ≤ 3 * m - 6 := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hy
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
  have ha : a ∈ parent m p q r := hsub (by simp)
  have hb : b ∈ parent m p q r := hsub (by simp)
  have hc : c ∈ parent m p q r := hsub (by simp)
  simp only [parent, mem_insert, block, mem_Icc] at ha hb hc
  simp [hab, hac, hbc]
  omega

/-- Exactly the four highest triple sums exceed the cutoff at the first right extension. -/
theorem parent_three_top {m p q r : ℤ} (hm : 7 ≤ m) (hp : 0 < p) (hpq : p < q)
    (hqr : q < r) :
    (sums 3 (parent m p q r)).filter (3 * m - 10 < ·) = Icc (3 * m - 9) (3 * m - 6) := by
  have hblock : block m ⊆ parent m p q r := by
    intro x hx
    simp [parent, hx]
  have hmono : sums 3 (block m) ⊆ sums 3 (parent m p q r) :=
    image_subset_image (powersetCard_mono hblock)
  rw [block_three hm] at hmono
  ext y
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨hy, habove⟩
    exact ⟨by omega, (parent_three_bounds hm hp hpq hqr hy).2⟩
  · intro hy
    exact ⟨hmono (mem_Icc.mpr ⟨by omega, hy.2⟩), by omega⟩

/-- Every size from four new sums through complete separation occurs at some `u ≥ m`. -/
theorem parent_right_extension {m p q r t : ℤ} (hm : 7 ≤ m) (hp : 0 < p) (hpq : p < q)
    (hqr : q < r) (hX : sums 4 (parent m p q r) = Icc (-p - q - r) (4 * m - 10))
    (ht₁ : ((sums 4 (parent m p q r)).card : ℤ) + 4 ≤ t)
    (ht₂ : t ≤ ((sums 4 (parent m p q r)).card : ℤ) + (sums 3 (parent m p q r)).card) :
    ∃ u : ℤ, m ≤ u ∧ ((sums 4 (insert u (parent m p q r))).card : ℤ) = t := by
  let Y := sums 3 (parent m p q r)
  have hl (y : ℤ) (hy : y ∈ Y) : -p - q - r ≤ y := (parent_three_bounds hm hp hpq hqr hy).1
  have hstart : (Y.filter (3 * m - 10 < ·)).card = 4 := by
    rw [show Y.filter (3 * m - 10 < ·) = _ from parent_three_top hm hp hpq hqr, Int.card_Icc]
    omega
  have hend : Y.filter (-p - q - r - 1 < ·) = Y := by
    apply filter_eq_self.mpr
    intro y hy
    have := hl y hy
    omega
  obtain ⟨c, hc, hcount⟩ := threshold_card_intermediate Y
    (k := t - (sums 4 (parent m p q r)).card) (show -p - q - r - 1 ≤ 3 * m - 10 by omega)
    (by rw [hstart]; omega) (by rw [hend]; dsimp [Y]; omega)
  let u := 4 * m - 10 - c
  have hu : m ≤ u := by dsimp [u]; omega
  have hcut : 4 * m - 10 - u = c := by dsimp [u]; omega
  have hfresh : u ∉ parent m p q r := by
    simp only [parent, mem_insert, block, mem_Icc]
    omega
  have hcard := card_interval_union_image (h := 4 * m - 10) (u := u)
    (show ∀ y ∈ Y, -p - q - r ≤ u + y by
      intro y hy
      have := hl y hy
      omega)
  refine ⟨u, hu, ?_⟩
  rw [sums_insert (j := 3) hfresh, hX, hcard, hcut, Nat.cast_add, ← hX, hcount]
  omega

end Fourfold
