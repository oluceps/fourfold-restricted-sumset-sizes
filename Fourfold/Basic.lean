/-
Copyright (c) 2026 Secia Y. Ng. All rights reserved.
Released under Apache 2.0 license as described in data/LICENSE.
Authors: Secia Y. Ng
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval

/-!
# Restricted sumsets

`sums j A` is the set of sums of `j` distinct elements of a finite set of integers.
-/

@[expose] public section

open scoped BigOperators

namespace Fourfold

/-- Distinct sums of `j` distinct elements of `A`. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

theorem sums_insert {j : ℕ} {A : Finset ℤ} {t : ℤ} (ht : t ∉ A) :
    sums (j + 1) (insert t A) = sums (j + 1) A ∪ (sums j A).image (t + ·) := by
  rw [sums, Finset.powersetCard_succ_insert ht, Finset.image_union]
  congr 1
  rw [Finset.image_image, sums, Finset.image_image]
  apply Finset.image_congr
  intro U hU
  change ∑ u ∈ insert t U, u = t + ∑ u ∈ U, u
  exact Finset.sum_insert (fun h => ht ((Finset.mem_powersetCard.mp hU).1 h))

theorem sums_one (A : Finset ℤ) : sums 1 A = A := by
  ext x
  simp only [sums, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨U, ⟨hU, hc⟩, hsum⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    simp only [Finset.sum_singleton] at hsum
    exact hsum ▸ hU (Finset.mem_singleton_self u)
  · intro hx
    exact ⟨{x}, ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩,
      Finset.sum_singleton _ _⟩

open Finset

/-- Translating all points by `v` translates the restricted `j`-sums by `j * v`. -/
theorem sums_image_add_left (v : ℤ) (A : Finset ℤ) (j : ℕ) :
    sums j (A.image (v + ·)) = (sums j A).image ((j : ℤ) * v + ·) := by
  let e : ℤ ↪ ℤ := ⟨(v + ·), add_right_injective v⟩
  change sums j (A.image e) = _
  rw [← map_eq_image, sums, powersetCard_map, map_eq_image, image_image, sums, image_image]
  apply image_congr
  intro U hU
  change ∑ x ∈ U.map e, x = j * v + ∑ x ∈ U, x
  rw [sum_map]
  change ∑ x ∈ U, (v + x) = _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2]

private theorem ico_succ (n : ℕ) :
    Ico (0 : ℤ) (↑(n + 1) : ℤ) = insert (n : ℤ) (Ico 0 (n : ℤ)) := by
  ext x
  simp only [mem_Ico, mem_insert, Nat.cast_add, Nat.cast_one]
  omega

private theorem ico_eq_icc (n : ℕ) : Ico (0 : ℤ) (n : ℤ) = Icc 0 ((n : ℤ) - 1) := by
  ext x
  simp only [mem_Ico, mem_Icc]
  omega

theorem image_add_icc (t a b : ℤ) :
    (Icc a b).image (t + ·) = Icc (t + a) (t + b) := by
  ext x
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    omega
  · intro hx
    exact ⟨x - t, by omega, by omega⟩

theorem icc_union_icc {a b c d : ℤ} (hac : a ≤ c) (hbd : b ≤ d)
    (hcb : c ≤ b + 1) : Icc a b ∪ Icc c d = Icc a d := by
  ext x
  simp only [mem_union, mem_Icc]
  omega

private theorem sums_two_ico (n : ℕ) (hn : 2 ≤ n) :
    sums 2 (Ico (0 : ℤ) (n : ℤ)) = Icc 1 (2 * (n : ℤ) - 3) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : (n : ℤ) ∉ Ico (0 : ℤ) (n : ℤ) := by simp
    rw [ico_succ, sums_insert (j := 1) ht, ih, sums_one, ico_eq_icc, image_add_icc,
      icc_union_icc (by omega) (by omega) (by omega)]
    congr 1
    omega

private theorem sums_three_ico (n : ℕ) (hn : 3 ≤ n) :
    sums 3 (Ico (0 : ℤ) (n : ℤ)) = Icc 3 (3 * (n : ℤ) - 6) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : (n : ℤ) ∉ Ico (0 : ℤ) (n : ℤ) := by simp
    rw [ico_succ, sums_insert (j := 2) ht, ih, sums_two_ico n (by omega), image_add_icc,
      icc_union_icc (by omega) (by omega) (by omega)]
    congr 1
    omega

private theorem sums_four_ico (n : ℕ) (hn : 4 ≤ n) :
    sums 4 (Ico (0 : ℤ) (n : ℤ)) = Icc 6 (4 * (n : ℤ) - 10) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have ht : (n : ℤ) ∉ Ico (0 : ℤ) (n : ℤ) := by simp
    rw [ico_succ, sums_insert (j := 3) ht, ih, sums_three_ico n (by omega), image_add_icc,
      icc_union_icc (by omega) (by omega) (by omega)]
    congr 1
    omega

def block (m : ℤ) : Finset ℤ := Icc 0 (m-1)

def parent (m p q r : ℤ) : Finset ℤ :=
  insert (-r) (insert (-q) (insert (-p) (block m)))

private theorem block_eq (m : ℤ) (hm : 4 ≤ m) : block m = Ico 0 (m.toNat : ℤ) := by
  ext x
  simp only [block, mem_Ico, mem_Icc]
  omega

theorem block_two_of_four {m : ℤ} (hm : 4 ≤ m) : sums 2 (block m) = Icc 1 (2*m-3) := by
  rw [block_eq m hm, sums_two_ico m.toNat (by omega), Int.toNat_of_nonneg (by omega)]

theorem block_three_of_four {m : ℤ} (hm : 4 ≤ m) : sums 3 (block m) = Icc 3 (3*m-6) := by
  rw [block_eq m hm, sums_three_ico m.toNat (by omega), Int.toNat_of_nonneg (by omega)]

theorem block_four_of_four {m : ℤ} (hm : 4 ≤ m) : sums 4 (block m) = Icc 6 (4*m-10) := by
  rw [block_eq m hm, sums_four_ico m.toNat (by omega), Int.toNat_of_nonneg (by omega)]

theorem block_two {m : ℤ} (hm : 7 ≤ m) : sums 2 (block m) = Icc 1 (2*m-3) :=
  block_two_of_four (by omega)

theorem block_three {m : ℤ} (hm : 7 ≤ m) : sums 3 (block m) = Icc 3 (3*m-6) :=
  block_three_of_four (by omega)

theorem block_four {m : ℤ} (hm : 7 ≤ m) : sums 4 (block m) = Icc 6 (4*m-10) :=
  block_four_of_four (by omega)

end Fourfold
