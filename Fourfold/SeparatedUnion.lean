module

public import Fourfold.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Separated unions of restricted sumsets

Keep `A` fixed and send each `b ∈ B` to `M * (b + N)`. A subset using `i` points
from the copy has sum `M * (N * i + b) + a`, where `b` and `a` are the original
subsums. All subsums of a finite set `S` lie between the sum of its negative
terms and the sum of its positive terms. The width of this interval is the sum
of the absolute values, so two successive radix divisions recover `i`, `b`, and `a`.
-/

@[expose] public section

namespace Fourfold

open Finset

/-- Keep `A` and adjoin the affine image of `B`. -/
def separatedUnion (A B : Finset ℤ) (M N : ℤ) : Finset ℤ :=
  A ∪ B.image (fun b => M * (b + N))

/-- Restricted `j`-sums using exactly `i` points of the affine copy, for `i ≤ j`. -/
def separatedRow (A B : Finset ℤ) (M N : ℤ) (j i : ℕ) : Finset ℤ :=
  ((sums i B) ×ˢ (sums (j - i) A)).image fun p => M * (N * (i : ℤ) + p.1) + p.2

private theorem subsum_bounds {S : Finset ℤ} {k : ℕ} {x : ℤ} (hx : x ∈ sums k S) :
    (∑ s ∈ S, min s 0) ≤ x ∧ x ≤ ∑ s ∈ S, max s 0 := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
  have hsub := (mem_powersetCard.mp hU).1
  exact ⟨(sum_le_sum_of_subset_of_nonpos hsub (fun s _ _ => min_le_right s 0)).trans
      (sum_le_sum fun s _ => min_le_left s 0),
    (sum_le_sum (s := U) fun s _ => le_max_left s 0).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => le_max_right s 0)⟩

/-- Shift the common subsum interval to start at zero before taking the quotient. -/
private theorem subsum_radix {S : Finset ℤ} {M u v x y : ℤ} {k l : ℕ}
    (hM : (∑ s ∈ S, |s|) < M) (hx : x ∈ sums k S) (hy : y ∈ sums l S)
    (he : M * u + x = M * v + y) : u = v ∧ x = y := by
  let lo := ∑ s ∈ S, min s 0
  have width : (∑ s ∈ S, max s 0) - lo = ∑ s ∈ S, |s| := by
    simp [lo, ← sum_sub_distrib, max_sub_min_eq_abs]
  have decode {n : ℕ} {a : ℤ} (ha : a ∈ sums n S) (q : ℤ) :
      (M * q + a - lo) / M = q := by
    obtain ⟨hl, hu⟩ := subsum_bounds ha
    change lo ≤ a at hl
    rw [add_sub_assoc, Int.mul_add_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  have huv : u = v := by rw [← decode hx u, he, decode hy v]
  exact ⟨huv, add_left_cancel (huv ▸ he)⟩

variable {A B : Finset ℤ} {M N : ℤ}

/-- An encoded sum determines the number of copied points and both original subsums. -/
theorem separatedUnion_inj (hM : (∑ a ∈ A, |a|) < M) (hN : (∑ b ∈ B, |b|) < N)
    {i i' k k' : ℕ} {b b' a a' : ℤ} (hb : b ∈ sums i B) (hb' : b' ∈ sums i' B)
    (ha : a ∈ sums k A) (ha' : a' ∈ sums k' A)
    (he : M * (N * (i : ℤ) + b) + a = M * (N * (i' : ℤ) + b') + a') :
    i = i' ∧ b = b' ∧ a = a' := by
  obtain ⟨hrow, haa⟩ := subsum_radix hM ha ha' he
  obtain ⟨hi, hbb⟩ := subsum_radix hN hb hb' hrow
  exact ⟨Int.ofNat_inj.mp hi, hbb, haa⟩

private theorem radix_pos {S : Finset ℤ} {R : ℤ} (h : (∑ s ∈ S, |s|) < R) : 0 < R :=
  (sum_nonneg (fun s (_ : s ∈ S) => abs_nonneg s)).trans_lt h

private theorem abs_lt_radix {S : Finset ℤ} {R s : ℤ} (h : (∑ s ∈ S, |s|) < R)
    (hs : s ∈ S) : |s| < R :=
  (single_le_sum (fun x _ => abs_nonneg x) hs).trans_lt h

private theorem le_affine_point (hM : 0 < M) (hN : (∑ b ∈ B, |b|) < N)
    {b : ℤ} (hb : b ∈ B) : M ≤ M * (b + N) := by
  have h := abs_lt.mp (abs_lt_radix hN hb)
  simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ b + N by omega) hM.le

private theorem disjoint_affine_image (hM : (∑ a ∈ A, |a|) < M) (hN : (∑ b ∈ B, |b|) < N) :
    Disjoint A (B.image fun b => M * (b + N)) := by
  apply disjoint_left.mpr
  intro a ha h
  obtain ⟨b, hb, rfl⟩ := mem_image.mp h
  exact (not_lt_of_ge (le_affine_point (radix_pos hM) hN hb)) (abs_lt.mp (abs_lt_radix hM ha)).2

private theorem sums_affine_image (hM : 0 < M) (B : Finset ℤ) (N : ℤ) (i : ℕ) :
    sums i (B.image fun b => M * (b + N)) = (sums i B).image (fun b => M * (N * (i : ℤ) + b)) := by
  let e : ℤ ↪ ℤ := ⟨fun b => M * (b + N), fun _ _ h => add_right_cancel ((mul_right_inj' hM.ne').mp h)⟩
  change sums i (B.image e) = _
  rw [← map_eq_image, sums, powersetCard_map, map_eq_image, image_image, sums, image_image]
  apply image_congr
  intro U hU
  change ∑ x ∈ U.map e, x = M * (N * (i : ℤ) + ∑ b ∈ U, b)
  rw [sum_map]
  change ∑ b ∈ U, M * (b + N) = _
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hU).2,
    mul_comm (i : ℤ) N, add_comm]

private theorem mem_sums_disjoint_union {T : Finset ℤ} (hd : Disjoint A T) {j : ℕ} {x : ℤ} :
    x ∈ sums j (A ∪ T) ↔ ∃ i ≤ j, ∃ b ∈ sums i T, ∃ a ∈ sums (j - i) A, b + a = x := by
  constructor
  · rintro hx
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hU
    have hT : U \ A ⊆ T := by
      intro t ht
      exact (mem_union.mp (hsub (mem_sdiff.mp ht).1)).resolve_left (mem_sdiff.mp ht).2
    have hc' := card_sdiff_add_card_inter U A
    refine ⟨(U \ A).card, by omega, _, mem_image.mpr ⟨U \ A, mem_powersetCard.mpr ⟨hT, rfl⟩, rfl⟩,
      _, mem_image.mpr ⟨U ∩ A, mem_powersetCard.mpr ⟨inter_subset_right, by omega⟩, rfl⟩, ?_⟩
    rw [← sum_union (disjoint_sdiff_inter U A), sdiff_union_inter]
  · rintro ⟨i, hi, b, hb, a, ha, rfl⟩
    obtain ⟨V, hV, rfl⟩ := mem_image.mp hb
    obtain ⟨U, hU, rfl⟩ := mem_image.mp ha
    obtain ⟨hVT, hcV⟩ := mem_powersetCard.mp hV
    obtain ⟨hUA, hcU⟩ := mem_powersetCard.mp hU
    have hd' := disjoint_of_subset_right hVT (disjoint_of_subset_left hUA hd)
    refine mem_image.mpr ⟨U ∪ V, mem_powersetCard.mpr ⟨union_subset_union hUA hVT, ?_⟩, ?_⟩
    · rw [card_union_of_disjoint hd', hcU, hcV, Nat.sub_add_cancel hi]
    · exact (sum_union hd').trans (add_comm _ _)

/-- The restricted sumset is the union of the rows indexed by the number of copied points. -/
theorem sums_separatedUnion (hM : (∑ a ∈ A, |a|) < M) (hN : (∑ b ∈ B, |b|) < N) (j : ℕ) :
    sums j (separatedUnion A B M N) = (range (j + 1)).biUnion (separatedRow A B M N j) := by
  ext x
  rw [separatedUnion, mem_sums_disjoint_union (disjoint_affine_image hM hN), mem_biUnion]
  simp only [sums_affine_image (radix_pos hM), separatedRow, mem_image, Prod.exists, mem_product,
    mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hi, _, ⟨b, hb, rfl⟩, a, ha, rfl⟩
    exact ⟨i, hi, b, a, ⟨hb, ha⟩, rfl⟩
  · rintro ⟨i, hi, b, a, ⟨hb, ha⟩, rfl⟩
    exact ⟨i, hi, _, ⟨b, hb, rfl⟩, a, ha, rfl⟩

/-- The same affine copy realizes the convolution of restricted-sumset sizes at every order. -/
theorem card_sums_separatedUnion (hM : (∑ a ∈ A, |a|) < M) (hN : (∑ b ∈ B, |b|) < N) (j : ℕ) :
    (sums j (separatedUnion A B M N)).card =
      ∑ i ∈ range (j + 1), (sums i B).card * (sums (j - i) A).card := by
  rw [sums_separatedUnion hM hN, card_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [separatedRow, card_image_of_injOn, card_product]
    intro p hp q hq he
    obtain ⟨_, hb, ha⟩ := separatedUnion_inj hM hN (mem_product.mp hp).1 (mem_product.mp hq).1
      (mem_product.mp hp).2 (mem_product.mp hq).2 he
    exact Prod.ext hb ha
  · intro i _ i' _ hii
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, he⟩ := mem_image.mp hx'
    exact hii (separatedUnion_inj hM hN (mem_product.mp hp).1 (mem_product.mp hq).1
      (mem_product.mp hp).2 (mem_product.mp hq).2 he.symm).1

/-- Place the copy above any prescribed lower bound while attaining every convolution equality. -/
theorem exists_separatedUnion (A B : Finset ℤ) (L : ℤ) :
    ∃ M N : ℤ, (∀ b ∈ B, L < M * (b + N)) ∧ A ⊆ separatedUnion A B M N ∧
      (separatedUnion A B M N).card = A.card + B.card ∧
      ∀ j, (sums j (separatedUnion A B M N)).card =
        ∑ i ∈ range (j + 1), (sums i B).card * (sums (j - i) A).card := by
  let M := max L (∑ a ∈ A, |a|) + 1
  let N := (∑ b ∈ B, |b|) + 1
  have hM : (∑ a ∈ A, |a|) < M := Int.lt_add_one_iff.mpr (le_max_right ..)
  have hN : (∑ b ∈ B, |b|) < N := Int.lt_add_one_iff.mpr le_rfl
  have hL : L < M := Int.lt_add_one_iff.mpr (le_max_left ..)
  refine ⟨M, N, fun b hb => hL.trans_le (le_affine_point (radix_pos hM) hN hb),
    subset_union_left, ?_, card_sums_separatedUnion hM hN⟩
  rw [separatedUnion, card_union_of_disjoint (disjoint_affine_image hM hN),
    card_image_of_injective _ (fun _ _ h => add_right_cancel ((mul_right_inj' (radix_pos hM).ne').mp h))]

end Fourfold
