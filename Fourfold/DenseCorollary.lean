module

public import Fourfold.Outliers

/-!
# Four-fold sums with a block of length `k - k.sqrt`

Taking `k.sqrt` outliers gives the exact block spectrum. The term counting sums
with three outliers and one block point already gives the explicit upper endpoint
`k * k.sqrt ^ 3 / 32` for a band of realizable cardinalities.
-/

public section

namespace Fourfold

private theorem sqrt_block_parameters {k : ℕ} (hk : 16 ≤ k) :
    4 ≤ k.sqrt ∧ 7 ≤ k - k.sqrt ∧ k.sqrt.choose 2 + 3 ≤ k - k.sqrt ∧
      k ≤ 2 * (k - k.sqrt) := by
  have hr : 4 ≤ k.sqrt := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show k.sqrt.succ ≤ 4 by omega)
    have := Nat.lt_succ_sqrt k
    omega
  have hfour : 4 * k.sqrt ≤ k := (Nat.mul_le_mul_right _ hr).trans (Nat.sqrt_le k)
  have hpairs : k.sqrt.choose 2 ≤ k / 2 := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_div_right ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.sqrt_le k))
  exact ⟨hr, by omega, by omega, by omega⟩

/-- With `⌊√k⌋` outliers, the exact interval of possible counts extends to `cap`. -/
theorem fourfold_sqrt_block_spectrum (k t : ℕ) (hk : 16 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ block (↑(k - k.sqrt) : ℤ) ⊆ A ∧ (sums 4 A).card = t) ↔
      4 * k - 15 ≤ t ∧ (t : ℤ) ≤ cap k.sqrt (k - k.sqrt : ℕ) := by
  obtain ⟨hr, hm, hw, _⟩ := sqrt_block_parameters hk
  simpa only [Nat.sub_add_cancel (show k.sqrt ≤ k by omega)] using
    block_spectrum_outliers (k - k.sqrt) k.sqrt t hr hm (Or.inr hw)

private theorem cube_le_sixteen_choose_three {r : ℕ} (hr : 4 ≤ r) :
    r ^ 3 ≤ 16 * r.choose 3 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h := Nat.descFactorial_eq_factorial_mul_choose (s + 4) 3
  simp [Nat.descFactorial_succ, Nat.factorial_succ] at h
  grind

/-- Every count from `4*k - 15` through `k * k.sqrt ^ 3 / 32` is realized by a
`k`-element set containing the consecutive block of length `k - k.sqrt`. -/
theorem fourfold_dense_initial_band (k t : ℕ) (hk : 16 ≤ k)
    (hlo : 4 * k - 15 ≤ t) (hhi : t ≤ k * k.sqrt ^ 3 / 32) :
    ∃ A : Finset ℤ, A.card = k ∧ block (↑(k - k.sqrt) : ℤ) ⊆ A ∧ (sums 4 A).card = t := by
  obtain ⟨hr, hm, _, hhalf⟩ := sqrt_block_parameters hk
  let m := k - k.sqrt
  have hcount : t ≤ m * k.sqrt.choose 3 := by
    apply hhi.trans (Nat.div_le_of_le_mul ?_)
    calc
      k * k.sqrt ^ 3 ≤ (2 * m) * (16 * k.sqrt.choose 3) :=
        Nat.mul_le_mul hhalf (cube_le_sixteen_choose_three hr)
      _ = 32 * (m * k.sqrt.choose 3) := by grind
  apply (fourfold_sqrt_block_spectrum k t hk).2
  refine ⟨hlo, ?_⟩
  calc
    (t : ℤ) ≤ (m : ℤ) * (k.sqrt.choose 3 : ℤ) := by exact_mod_cast hcount
    _ ≤ cap k.sqrt m := by
      have hm' : (7 : ℤ) ≤ m := by exact_mod_cast hm
      have h₁ := Int.mul_nonneg (Int.natCast_nonneg k.sqrt) (show 0 ≤ 3 * (m : ℤ) - 8 by omega)
      have h₂ := Int.mul_nonneg (Int.natCast_nonneg (k.sqrt.choose 2))
        (show 0 ≤ 2 * (m : ℤ) - 3 by omega)
      rw [cap, mul_comm (m : ℤ)]
      omega

end Fourfold
