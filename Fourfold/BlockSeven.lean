/-
Released under Apache 2.0 license as described in data/LICENSE.
-/
module

public import Fourfold.Basic

/-!
# Eleven-point witnesses containing the block `[0,6]`

Each row gives a range of targets, three fixed points outside the block, and the
fourth point at the start of the range. Increasing that point by one increases
the four-fold cardinality by one throughout the row.
-/

public section

namespace Fourfold

open Finset

private structure Run where
  lo : ℕ
  hi : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  start : ℤ

private def runs : List Run :=
  [⟨29, 47, 7, 8, 9, 10⟩, ⟨48, 76, 12, 14, 15, 17⟩,
   ⟨77, 114, 12, 23, 27, 29⟩, ⟨115, 145, 12, 23, 44, 53⟩,
   ⟨146, 153, 14, 25, 48, 84⟩, ⟨154, 160, 16, 29, 54, 97⟩]

private def Run.seed (r : Run) : Finset ℤ :=
  insert r.c (insert r.b (insert r.a (block 7)))

private def Run.top (r : Run) : ℤ := r.start + r.hi - r.lo + 2

/-- At the first shift, a final interval of four-sums overlaps an initial interval
of translated triple sums. The last shift makes the two sets disjoint. -/
private abbrev Run.Valid (r : Run) : Prop :=
  let P := r.seed
  let X := sums 4 P
  let Y := sums 3 P
  P.card = 10 ∧ Icc 0 6 ⊆ P ∧ (∀ p ∈ P, p < r.start) ∧
    X.card + Y.card = r.hi ∧ (∀ x ∈ X, x ≤ r.top) ∧ (∀ y ∈ Y, 3 ≤ y) ∧
    Icc (r.start + 3) r.top ⊆ X ∧ Icc 3 (r.top - r.start) ⊆ Y

private theorem runs_valid : ∀ r ∈ runs, r.Valid := by
  simp only [runs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [Run.Valid, Run.seed, Run.top, sums_insert (j := 3),
      sums_insert (j := 2), sums_insert (j := 1), Nat.reduceAdd, block_four, block_three,
      block_two, sums_one, image_add_icc] <;> decide +kernel

private theorem Run.realizes {r : Run} (h : r.Valid) {t : ℕ} (hlo : r.lo ≤ t) (hhi : t ≤ r.hi) :
    ∃ A : Finset ℤ, A.card = 11 ∧ Icc 0 6 ⊆ A ∧ (sums 4 A).card = t := by
  obtain ⟨hcard, hblock, hlt, htotal, hmax, hmin, htail, hhead⟩ := h
  let d : ℤ := r.start + t - r.lo
  have hstart : r.start ≤ d := by dsimp [d]; omega
  have hd : d ∉ r.seed := fun hd => (hlt d hd).not_ge hstart
  refine ⟨insert d r.seed, by rw [card_insert_of_notMem hd, hcard],
    hblock.trans (subset_insert _ _), ?_⟩
  have hinter : sums 4 r.seed ∩ (sums 3 r.seed).image (d + ·) = Icc (d + 3) r.top := by
    ext z
    simp only [mem_inter, mem_image, mem_Icc]
    constructor
    · rintro ⟨hz, y, hy, rfl⟩
      exact ⟨by have := hmin y hy; omega, hmax _ hz⟩
    · rintro ⟨hz₁, hz₂⟩
      exact ⟨htail (mem_Icc.mpr ⟨by omega, hz₂⟩), z - d,
        hhead (mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩
  have hsize : (r.top + 1 - (d + 3)).toNat = r.hi - t := by
    dsimp [Run.top, d]
    omega
  have hu := card_union_add_card_inter (sums 4 r.seed) ((sums 3 r.seed).image (d + ·))
  rw [hinter, Int.card_Icc, hsize, card_image_of_injective _ (add_right_injective d), htotal] at hu
  rw [sums_insert (j := 3) hd]
  change (sums 4 r.seed ∪ (sums 3 r.seed).image (d + ·)).card = t
  omega

/-- Every target from 29 through 160 occurs with the same prescribed seven-point block. -/
theorem blockSeven_range (t : ℕ) (hlo : 29 ≤ t) (hhi : t ≤ 160) :
    ∃ A : Finset ℤ, A.card = 11 ∧ Icc 0 6 ⊆ A ∧ (sums 4 A).card = t := by
  have hcover : ∃ r ∈ runs, r.lo ≤ t ∧ t ≤ r.hi := by
    simp [runs]
    omega
  obtain ⟨r, hr, hl, hu⟩ := hcover
  exact Run.realizes (runs_valid r hr) hl hu

/-- In particular, the upper range 146 through 160 is realized with `[0,6]` fixed. -/
theorem blockSeven_upper_range (t : ℕ) (hlo : 146 ≤ t) (hhi : t ≤ 160) :
    ∃ A : Finset ℤ, A.card = 11 ∧ Icc 0 6 ⊆ A ∧ (sums 4 A).card = t :=
  blockSeven_range t (by omega) hhi

end Fourfold
