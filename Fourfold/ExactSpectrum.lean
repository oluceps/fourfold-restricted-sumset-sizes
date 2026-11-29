module

public import Fourfold.SmallOutlierSpectra
public import Fourfold.SmallBlockCertificate
public import Fourfold.LargeDeficits
public import Fourfold.FiniteDeficits

/-!
# Exact four-fold spectra for every prescribed consecutive block

Finite certificates supply the starting cases. The paired-row construction
extends the deficit witnesses to every budget needed in the block induction.
-/

public section

namespace Fourfold

open Finset

/-- All starting cases for the block induction. -/
theorem smallBlockSpectra : SmallBlockSpectra :=
  smallBlockSpectra_of_finite smallBlockLayer_certificate

/-- All pure deficits required by the block induction. -/
theorem pureFourDeficitThreshold : PureFourDeficitThreshold :=
  pureFourDeficitThreshold_of_bounded pureFourDeficitThreshold_finite

/-- The exact four-fold spectrum with the initial block `[0,m-1]` prescribed. -/
theorem block_spectrum_exact (m r t : ℕ) (hm : 1 ≤ m) (hk : 4 ≤ m+r) :
    (∃ A : Finset ℤ, A.card = m+r ∧ block m ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m+r)-15 ≤ t ∧ (t : ℤ) ≤ weight r (block m) :=
  block_spectrum_total smallBlockSpectra pureFourDeficitThreshold m r t hm hk

/-- The exact four-fold spectrum with a block starting at any prescribed integer. -/
theorem consecutive_spectrum_exact (m r t : ℕ) (a : ℤ) (hm : 1 ≤ m) (hk : 4 ≤ m+r) :
    (∃ A : Finset ℤ, A.card = m+r ∧ Icc a (a + (m : ℤ) - 1) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m+r)-15 ≤ t ∧ (t : ℤ) ≤ weight r (block m) :=
  consecutive_spectrum_total smallBlockSpectra pureFourDeficitThreshold m r t a hm hk

/-- The full unrestricted interval is attained with three consecutive points prescribed. -/
theorem fourfold_spectrum_exact_with_three (k t : ℕ) (hk : 4 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ block 3 ⊆ A ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ k.choose 4 :=
  fourfold_spectrum_total smallBlockSpectra pureFourDeficitThreshold k t hk

/-- The unrestricted integer four-fold spectrum for every `k ≥ 4`. -/
theorem fourfold_spectrum_exact (k t : ℕ) (hk : 4 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ k.choose 4 := by
  constructor
  · rintro ⟨A, hc, rfl⟩
    constructor
    · rw [← hc]
      exact sums_four_lower_bound A (hc ▸ hk)
    · rw [← hc, ← card_powersetCard, sums]
      exact card_image_le
  · intro ht
    obtain ⟨A, hc, _, hs⟩ := (fourfold_spectrum_exact_with_three k t hk).2 ht
    exact ⟨A, hc, hs⟩

end Fourfold
