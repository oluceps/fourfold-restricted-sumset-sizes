module

public import Fourfold.Uniform
public import Fourfold.Bounds
public import Fourfold.Cap
public import Fourfold.Gradient
public import Fourfold.Tuning
public import Fourfold.Tagged

public section

namespace Fourfold

open Finset

/-- The upper band is realized by four points outside `[0,m-1]`. -/
theorem block_upper_band {m t : ℤ} (hm : 7 ≤ m) (hl : 20*m-35 ≤ t) (hu : t ≤ 32*m-64) :
    ∃ A : Finset ℤ, (A.card : ℤ) = m+4 ∧ block m ⊆ A ∧ ((sums 4 A).card : ℤ) = t := by
  obtain ⟨v, d, hv, hv', hd, hd', ht⟩ := taggedTotal_block_bridge hm hl hu
  obtain ⟨s, hs, hs', hover⟩ := tuning m v d hm hv hv' hd hd'
  let B := insert v (block m)
  have hB (b : ℤ) (hb : b ∈ B) : 0 ≤ b ∧ b ≤ 4*m := by
    simp only [B, mem_insert, block, mem_Icc] at hb
    omega
  have hvfresh : v ∉ block m := by simp only [block, mem_Icc]; omega
  have hBc : (B.card : ℤ) = m+1 := by
    dsimp [B]
    rw [card_insert_of_notMem hvfresh, block, Int.card_Icc]
    omega
  obtain ⟨A, hsub, hc, hcount⟩ := exists_tagged_extension (B := B) (M := 4*m) (s := s)
    (by omega) hB hs hs'
  refine ⟨A, by omega, (subset_insert _ _).trans hsub, ?_⟩
  simpa only [hcount, B, hover] using ht

/-- The exact four-fold spectrum with a prescribed block of `k−4` consecutive points. -/
theorem fourfold_block_spectrum (k t : ℕ) (hk : 11 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ Icc 0 ((k : ℤ)-5) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ 32*k-192 := by
  constructor
  · rintro ⟨A, hc, hb, rfl⟩
    have hl := sums_four_lower_bound A (by omega)
    have hu := block_cap (A := A) (m := (k : ℤ)-4) (by omega) (by omega) (by
      intro x hx
      apply hb
      simp only [block, mem_Icc] at hx ⊢
      omega)
    omega
  · rintro ⟨hl, hu⟩
    by_cases h : t ≤ 26*k-141
    · exact fourfold_lower_band k t hk hl h
    obtain ⟨A, hc, hb, ht⟩ := block_upper_band (m := (k : ℤ)-4) (t := (t : ℤ))
      (by omega) (by omega) (by omega)
    refine ⟨A, by omega, ?_, by omega⟩
    intro x hx
    apply hb
    simp only [block, mem_Icc] at hx ⊢
    omega

/-- Allowing the consecutive block to start at any integer gives the same spectrum. -/
theorem fourfold_consecutive_spectrum (k t : ℕ) (hk : 11 ≤ k) :
    (∃ (A : Finset ℤ) (a : ℤ), A.card = k ∧ Icc a (a+(k : ℤ)-5) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ 32*k-192 := by
  constructor
  · rintro ⟨A, a, hc, hb, rfl⟩
    have hl := sums_four_lower_bound A (by omega)
    have hu := block_cap_translate (A := A) (m := (k : ℤ)-4) (a := a)
      (by omega) (by omega) (by
        intro x hx
        apply hb
        simp only [mem_Icc] at hx ⊢
        omega)
    omega
  · intro h
    obtain ⟨A, hc, hb, ht⟩ := (fourfold_block_spectrum k t hk).2 h
    exact ⟨A, 0, hc, by simpa using hb, ht⟩

end Fourfold
