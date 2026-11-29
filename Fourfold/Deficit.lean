module

public import Fourfold.Padding
public import Fourfold.SeparatedUnion
public import Fourfold.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Deficits of separated unions

Each missing order-`i` sum of the affine copy reduces the order-`j` binomial
profile by the number of restricted `(j - i)`-sums of the fixed set.
-/

public section

namespace Fourfold

open Finset

/-- The restricted sums have maximal cardinalities below order four and deficit `d` at order four. -/
structure PureFourDeficit (G : Finset ℤ) (d : ℤ) : Prop where
  card_sums_lt_four : ∀ j < 4, (sums j G).card = G.card.choose j
  card_sums_four : ((sums 4 G).card : ℤ) = (G.card.choose 4 : ℤ) - d

private theorem card_sums_zero (A : Finset ℤ) : (sums 0 A).card = 1 := by
  simp [sums]

private theorem profile_deficit_of_convolution {B G C : Finset ℤ} {j : ℕ}
    (hs : (sums j C).card = ∑ i ∈ range (j + 1), (sums i G).card * (sums (j - i) B).card) :
    ((sums j C).card : ℤ) = profile G.card (fun k => (sums k B).card) j -
      ∑ i ∈ range (j + 1), ((G.card.choose i : ℤ) - (sums i G).card) * (sums (j - i) B).card := by
  rw [hs, Nat.cast_sum, profile, ← sum_sub_distrib]
  simp only [Nat.cast_mul, sub_mul, sub_sub_cancel]

private theorem four_deficit_of_convolution {B G C : Finset ℤ} {d : ℤ}
    (hG : PureFourDeficit G d)
    (hs : (sums 4 C).card = ∑ i ∈ range (4 + 1), (sums i G).card * (sums (4 - i) B).card) :
    ((sums 4 C).card : ℤ) = weight G.card B - d := by
  rw [profile_deficit_of_convolution hs, profile_four, ← weight]
  simp [sum_range_succ, hG.card_sums_lt_four 0 (by decide), hG.card_sums_lt_four 1 (by decide),
    hG.card_sums_lt_four 2 (by decide), hG.card_sums_lt_four 3 (by decide), hG.card_sums_four,
    card_sums_zero]

/-- Adjoining an affine copy of `G` with pure deficit `d` gives `weight G.card B - d` four-sums. -/
theorem exists_separatedUnion_four_deficit (B : Finset ℤ) (L : ℤ) {G : Finset ℤ} {d : ℤ}
    (hG : PureFourDeficit G d) :
    ∃ M N : ℤ, (∀ g ∈ G, L < M * (g + N)) ∧ B ⊆ separatedUnion B G M N ∧
      (separatedUnion B G M N).card = B.card + G.card ∧
      ((sums 4 (separatedUnion B G M N)).card : ℤ) = weight G.card B - d := by
  obtain ⟨M, N, hL, hB, hc, hs⟩ := exists_separatedUnion B G L
  exact ⟨M, N, hL, hB, hc, four_deficit_of_convolution hG (hs 4)⟩

-- Vandermonde's identity follows by applying Pascal's recurrence to the profile.
private theorem profile_choose (p q j : ℕ) :
    profile q (fun k => (p.choose k : ℤ)) j = ((p + q).choose j : ℤ) := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [profile_succ_succ, ih, ih, Nat.add_succ p q, Nat.choose_succ_succ, Nat.cast_add, add_comm]

/-- Separated union preserves maximal lower orders and adds the two order-four deficits. -/
theorem exists_separatedUnion_add_deficits (L : ℤ) {G₁ G₂ : Finset ℤ} {d₁ d₂ : ℤ}
    (h₁ : PureFourDeficit G₁ d₁) (h₂ : PureFourDeficit G₂ d₂) :
    ∃ M N : ℤ, (∀ g ∈ G₂, L < M * (g + N)) ∧ G₁ ⊆ separatedUnion G₁ G₂ M N ∧
      (separatedUnion G₁ G₂ M N).card = G₁.card + G₂.card ∧
      PureFourDeficit (separatedUnion G₁ G₂ M N) (d₁ + d₂) := by
  obtain ⟨M, N, hL, hsub, hc, hs⟩ := exists_separatedUnion G₁ G₂ L
  refine ⟨M, N, hL, hsub, hc, ⟨?_, ?_⟩⟩
  · intro j hj
    apply Int.ofNat_inj.mp
    rw [hs j, hc, ← profile_choose, Nat.cast_sum, profile]
    refine sum_congr rfl fun i hi => ?_
    have hij := mem_range_succ_iff.mp hi
    rw [Nat.cast_mul, h₂.card_sums_lt_four i (hij.trans_lt hj),
      h₁.card_sums_lt_four (j - i) ((Nat.sub_le j i).trans_lt hj)]
  · rw [four_deficit_of_convolution h₂ (hs 4), hc, ← profile_choose, profile, weight]
    simp [sum_range_succ, h₁.card_sums_lt_four 2 (by decide),
      h₁.card_sums_lt_four 3 (by decide), h₁.card_sums_four]
    omega

/-- Separated singletons give a maximal profile at every order. -/
theorem exists_pureFourDeficit_zero (q : ℕ) :
    ∃ G : Finset ℤ, G.card = q ∧ PureFourDeficit G 0 := by
  obtain ⟨G, _, hc, _, hs⟩ := exists_padded_profile (∅ : Finset ℤ) (by simp) q
  have he (j : ℕ) : ((sums j (∅ : Finset ℤ)).card : ℤ) = ((0 : ℕ).choose j : ℤ) := by
    cases j with
    | zero => simp [card_sums_zero]
    | succ j => simp [sums]
  simp only [card_empty, zero_add] at hc
  simp only [he, profile_choose, zero_add] at hs
  refine ⟨G, hc, ⟨fun j _ => ?_, ?_⟩⟩
  · exact Int.ofNat_inj.mp (hc ▸ hs j)
  · simpa only [hc, sub_zero] using hs 4

/-- Adding separated singletons increases the point budget while preserving the deficit. -/
theorem exists_pureFourDeficit_pad {G : Finset ℤ} {d : ℤ} {q : ℕ}
    (h : PureFourDeficit G d) (hq : G.card ≤ q) :
    ∃ C : Finset ℤ, C.card = q ∧ PureFourDeficit C d := by
  obtain ⟨P, hP, hp⟩ := exists_pureFourDeficit_zero (q - G.card)
  obtain ⟨M, N, _, _, hc, hdef⟩ := exists_separatedUnion_add_deficits 0 h hp
  exact ⟨separatedUnion G P M N, by omega, by simpa only [add_zero] using hdef⟩

/-- A single affine extension realizes the exact deficit from the binomial profile at every order.
In order four, the deficit in order three of `G` is multiplied by `B.card`. -/
theorem exists_separatedUnion_profile_deficit (B G : Finset ℤ) (L : ℤ) :
    ∃ M N : ℤ, (∀ g ∈ G, L < M * (g + N)) ∧ B ⊆ separatedUnion B G M N ∧
      (separatedUnion B G M N).card = B.card + G.card ∧
      ∀ j, ((sums j (separatedUnion B G M N)).card : ℤ) =
        profile G.card (fun k => (sums k B).card) j -
          ∑ i ∈ range (j + 1), ((G.card.choose i : ℤ) - (sums i G).card) * (sums (j - i) B).card := by
  obtain ⟨M, N, hL, hB, hc, hs⟩ := exists_separatedUnion B G L
  exact ⟨M, N, hL, hB, hc, fun j => profile_deficit_of_convolution (hs j)⟩

end Fourfold
