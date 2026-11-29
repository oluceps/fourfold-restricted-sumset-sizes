module

public import Fourfold.Spectrum
public import Fourfold.Weighted
public import Fourfold.TagProfile
public import Fourfold.Padding

public section

namespace Fourfold

open Finset

/-- Three adjustable tags followed by `b` separated points give the weights for `b+3`
large points. Only the four-sum count pays the deficit. -/
private theorem pad_profile (b : ℕ) (B A : Finset ℤ) (d : ℤ)
    (hpos : ∀ x ∈ A, 0 ≤ x) (hc : A.card = B.card+3)
    (hfour : ((sums 4 A).card : ℤ) = taggedTotal B - d)
    (hthree : ((sums 3 A).card : ℤ) = (sums 3 B).card + 3*((sums 2 B).card : ℤ) + 3*(B.card : ℤ)+1)
    (htwo : ((sums 2 A).card : ℤ) = (sums 2 B).card + 3*(B.card : ℤ)+3) :
    ∃ C : Finset ℤ, A ⊆ C ∧ C.card = A.card+b ∧ ((sums 4 C).card : ℤ) = weight (b+3) B - d := by
  obtain ⟨C, hsub, hcard, h⟩ := exists_padded A hpos b
  refine ⟨C, hsub, hcard, ?_⟩
  rw [h, hfour, hthree, htwo, hc]
  simp only [weight, taggedTotal, Nat.choose_succ_succ, Nat.choose_one_right,
    Nat.choose_zero_right, Nat.cast_add, Nat.cast_succ]
  grind

/-- Between the caps for consecutive outlier counts, tune one four-sum collision and
preserve it while adjoining the other, widely separated points. -/
private theorem cap_bridge {m t : ℤ} (b : ℕ) (hm : 7 ≤ m)
    (hwide : ((b+4).choose 2 : ℤ)+3 ≤ m) (hl : cap (b+3) (m+1) ≤ t)
    (hu : t ≤ cap (b+4) m) :
    ∃ A : Finset ℤ, (A.card : ℤ) = m+(b+4 : ℕ) ∧ block m ⊆ A ∧ ((sums 4 A).card : ℤ) = t := by
  obtain ⟨v, d, hv, hv', hd, hd', ht⟩ := weight_block_bridge hm hl hu
  have hpas : (b+4).choose 2 = (b+3) + (b+3).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have hdmax : d ≤ m-3 := by
    rw [hpas, Nat.cast_add] at hwide
    unfold weightStep at hd'
    omega
  let B := insert v (block m)
  obtain ⟨A, hBA, hcard, hpos, hfour, hthree, htwo⟩ := exists_tagged_block_profile hm hv hv' hd hdmax
  obtain ⟨C, hAC, hC, hs⟩ := pad_profile b B A d hpos hcard hfour hthree htwo
  have hvfresh : v ∉ block m := by simp only [block, mem_Icc]; omega
  have hBc : (B.card : ℤ) = m+1 := by dsimp [B]; rw [card_insert_of_notMem hvfresh, block, Int.card_Icc]; omega
  change A.card = B.card+3 at hcard
  exact ⟨C, by omega, ((subset_insert _ _).trans hBA).trans hAC, hs.trans ht⟩

/-- The exact restricted four-fold spectrum on `m+r` integers containing `[0,m-1]`,
with an arbitrary number `r ≥ 4` of additional points and a sufficiently long block. -/
theorem block_spectrum_outliers (m r t : ℕ) (hr : 4 ≤ r) (hm : 7 ≤ m)
    (hwide : r = 4 ∨ r.choose 2 + 3 ≤ m) :
    (∃ A : Finset ℤ, A.card = m+r ∧ block (m : ℤ) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m+r)-15 ≤ t ∧ (t : ℤ) ≤ cap r m := by
  constructor
  · rintro ⟨A, hc, hb, rfl⟩
    have lo := sums_four_lower_bound A (by omega)
    exact ⟨by omega, cap_of_block (r := r) (by omega) (by omega) hb⟩
  · rintro ⟨hlo, hhi⟩
    induction r, hr using Nat.le_induction generalizing m with
    | base =>
      rw [cap_four] at hhi
      obtain ⟨A, hA, hB, ht⟩ := (fourfold_block_spectrum (m+4) t (by omega)).2 ⟨hlo, by omega⟩
      refine ⟨A, hA, ?_, ht⟩
      intro x hx
      apply hB
      simp only [block, mem_Icc, Nat.cast_add, Nat.cast_ofNat] at hx ⊢
      omega
    | succ q hq ih =>
      have hlen : (q+1).choose 2 + 3 ≤ m := hwide.resolve_left (by omega)
      have pas : (q+1).choose 2 = q + q.choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]
      by_cases prev : (t : ℤ) ≤ cap q ((m : ℤ)+1)
      · obtain ⟨A, hc, hb, ht⟩ := ih (m := m+1) (by omega) (Or.inr (by omega)) (by omega) (by simpa using prev)
        refine ⟨A, by omega, ?_, ht⟩
        intro x hx
        apply hb
        simp only [block, mem_Icc, Nat.cast_add, Nat.cast_one] at hx ⊢
        omega
      · obtain ⟨b, hb⟩ : ∃ b, q = b+3 := ⟨q-3, by omega⟩
        subst q
        obtain ⟨A, hc, hI, ht⟩ := cap_bridge (m := (m : ℤ)) b (by omega)
          (by exact_mod_cast hlen) (le_of_not_ge prev) hhi
        exact ⟨A, by omega, hI, by omega⟩

/-- Counting with a block of any starting point gives the same cap. -/
theorem outlier_cap_of_interval {m r : ℕ} {a : ℤ} {A : Finset ℤ} (hm : 7 ≤ m)
    (hc : A.card = m+r) (hb : Icc a (a+(m : ℤ)-1) ⊆ A) :
    ((sums 4 A).card : ℤ) ≤ cap r m := by
  let C := A.image (-a + ·)
  have hcard : C.card = A.card := card_image_of_injective _ (add_right_injective _)
  have hblock : block (m : ℤ) ⊆ C := by
    intro x hx
    refine mem_image.mpr ⟨a+x, hb ?_, by omega⟩
    simp only [block, mem_Icc] at hx ⊢
    omega
  have h := cap_of_block (r := r) (by omega) (show (C.card : ℤ) = ↑m + ↑r by omega) hblock
  simpa only [C, sums_image_add_left, card_image_of_injective _ (add_right_injective _)] using h

/-- In the layer strictly above the previous cap, `m` is the largest possible length
of a consecutive run among all witnesses of this four-fold cardinality. -/
theorem longest_block_layer (m r t : ℕ) (hr : 5 ≤ r) (hm : 7 ≤ m)
    (hwide : r.choose 2 + 3 ≤ m) (hl : 4*(m+r)-15 ≤ t) (hu : (t : ℤ) ≤ cap r m)
    (hprev : cap (r-1) ((m : ℤ)+1) < t) :
    (∃ A : Finset ℤ, A.card = m+r ∧ block (m : ℤ) ⊆ A ∧ (sums 4 A).card = t) ∧
      ∀ (A : Finset ℤ) (a : ℤ), A.card = m+r → (sums 4 A).card = t → ¬Icc a (a+(m : ℤ)) ⊆ A := by
  refine ⟨(block_spectrum_outliers m r t (by omega) hm (Or.inr hwide)).2 ⟨hl, hu⟩, ?_⟩
  intro A a hcard ht hlong
  have h := outlier_cap_of_interval (m := m+1) (r := r-1) (a := a) (A := A)
    (by omega) (by omega) (by
      rwa [show a + ((m+1 : ℕ) : ℤ) - 1 = a + m by omega])
  rw [ht] at h
  exact (not_le_of_gt hprev) (by simpa using h)

end Fourfold
