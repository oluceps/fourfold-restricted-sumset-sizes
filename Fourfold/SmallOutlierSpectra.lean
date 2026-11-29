module

public import Fourfold.FewOutliers
public import Fourfold.Outliers
public import Fourfold.Threshold

/-!
# Starting cases for the all-block spectrum

For at most 17 points outside the block, the existing long-block theorems and
finite witnesses above successive caps suffice. The induction uses the same
total number of points while lengthening the block by one.
-/

public section

namespace Fourfold

open Finset

/-- The first length covered by the long-block proofs at a fixed outlier count. -/
@[expose] def smallBlockCutoff (r : ℕ) : ℕ :=
  if r ≤ 3 then 8 else if r = 4 then 7 else r.choose 2 + 3

/-- Fill the starting cases using finite witnesses only for targets above the preceding cap. -/
theorem smallBlockSpectra_of_finite
    (hfinite : ∀ (m r t : ℕ), 1 ≤ m → 1 ≤ r → r ≤ 17 → m < smallBlockCutoff r →
      4 ≤ m+r → weight (r-1) (block ((m : ℤ)+1)) < t → (t : ℤ) ≤ weight r (block m) →
      ∃ A : Finset ℤ, A.card = m+r ∧ block m ⊆ A ∧ (sums 4 A).card = t) : SmallBlockSpectra := by
  intro m r
  induction r generalizing m with
  | zero =>
    intro t _ _ hk hl ht
    have hm : 4 ≤ (m : ℤ) := by omega
    have hc : (block (m : ℤ)).card = m := by rw [block, Int.card_Icc]; omega
    have hs : ((sums 4 (block (m : ℤ))).card : ℤ) = 4*(m : ℤ)-15 := by
      rw [block_four_of_four hm, Int.card_Icc]
      omega
    rw [weight_block_of_four 0 hm] at ht
    simp [cap] at ht
    exact ⟨block m, by omega, Subset.rfl, by omega⟩
  | succ q ih =>
    intro t hm hr hk hl ht
    by_cases hlong : smallBlockCutoff (q+1) ≤ m
    · by_cases hq : q+1 ≤ 3
      · exact block_spectrum_few_outliers m (q+1) t (by simpa [smallBlockCutoff, hq] using hlong)
          hq hl ht
      · have hq' : 4 ≤ q+1 := by omega
        have hm' : 7 ≤ m := by
          have h₂ : 6 ≤ (q+1).choose 2 :=
            (show 6 = (4 : ℕ).choose 2 by decide).le.trans (Nat.choose_le_choose 2 hq')
          by_cases he : q+1 = 4
          · simpa [smallBlockCutoff, he] using hlong
          · simp [smallBlockCutoff, hq, he] at hlong
            omega
        rw [weight_block (q+1) (by omega)] at ht
        apply (block_spectrum_outliers m (q+1) t hq' hm' ?_).2 ⟨hl, ht⟩
        by_cases he : q+1 = 4
        · exact Or.inl he
        · exact Or.inr (by simpa [smallBlockCutoff, hq, he] using hlong)
    · by_cases hp : (t : ℤ) ≤ weight q (block ((m+1 : ℕ) : ℤ))
      · obtain ⟨A, hc, hb, hs⟩ := ih (m+1) t (by omega) (by omega) (by omega) (by omega) hp
        exact ⟨A, by omega, (Icc_subset_Icc_right (by omega)).trans hb, hs⟩
      · exact hfinite m (q+1) t hm (by omega) hr (by omega) hk (by simpa using lt_of_not_ge hp) ht

end Fourfold
