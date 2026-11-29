module

public import Fourfold.PairDeficits
public import Fourfold.Threshold
import Mathlib.Data.Nat.Find

/-!
# From bounded deficits to all budgets

A balanced-quadruple construction on `2*i` points leaves `q - 2*i` points
for the remainder. At budgets at least 2048 the cubic lower bound reaches
all required deficits and the remainder is within the induction hypothesis.
-/

public section

namespace Fourfold

open Finset

private theorem deficit_budget {q d : ℕ} (hq : 2048 ≤ q) (hd : d ≤ (q+1).choose 2) :
    ∃ i : ℕ, 0 < i ∧ 17 ≤ q - 2*i ∧ 2*i ≤ q ∧
      (balancedQuadruples i).card ≤ d ∧ d - (balancedQuadruples i).card ≤ (q - 2*i + 1).choose 2 := by
  let n := q / 12
  have hn : 170 ≤ n := by dsimp [n]; omega
  have hqlo : 12*n ≤ q := by dsimp [n]; omega
  have hqhi : q+1 ≤ 13*n := by dsimp [n] at *; omega
  have hchoose : (q+1).choose 2 ≤ n^3 := by
    rw [Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    calc
      (q+1) * (q+1-1) ≤ (13*n) * (13*n) := Nat.mul_le_mul hqhi (by omega)
      _ = 169*(n*n) := by grind
      _ ≤ (2*n)*(n*n) := Nat.mul_le_mul_right _ (by omega)
      _ = 2*n^3 := by grind
  have htop : d ≤ (balancedQuadruples (4*n)).card :=
    hd.trans (hchoose.trans (cube_le_card_balancedQuadruples n))
  let P := fun i => (balancedQuadruples i).card ≤ d
  let i := Nat.findGreatest P (4*n)
  have h₁ : P 1 := by
    have hc : (balancedQuadruples 1).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨a,b,c,d⟩ hp
      simp only [mem_balancedQuadruples] at hp
      omega
    simp only [P, hc, Nat.zero_le]
  have hi : 1 ≤ i := Nat.le_findGreatest (by omega) h₁
  have hi' : i ≤ 4*n := Nat.findGreatest_le _
  have hdi : (balancedQuadruples i).card ≤ d := Nat.findGreatest_spec (by omega) h₁
  refine ⟨i, hi, by omega, by omega, hdi, ?_⟩
  by_cases he : i = 4*n
  · rw [he, Nat.sub_eq_zero_of_le htop]
    exact Nat.zero_le _
  · have hnext : d < (balancedQuadruples (i+1)).card :=
      Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (by change i < i+1; omega) (by omega))
    have hstep := card_balancedQuadruples_step i
    have hroom : i ≤ q - 2*i + 1 := by omega
    exact (show d - (balancedQuadruples i).card ≤ i.choose 2 by omega).trans
      (Nat.choose_le_choose 2 hroom)

/-- The paired-row construction extends the finite range by induction. -/
theorem pureFourDeficitThreshold_of_bounded
    (hfinite : ∀ q : ℕ, 17 ≤ q → q < 2048 → ∀ d : ℤ, 0 ≤ d → d ≤ ((q+1).choose 2 : ℤ) →
      ∃ G : Finset ℤ, G.card = q ∧ PureFourDeficit G d) : PureFourDeficitThreshold := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq d hd0 hd
    by_cases hlt : q < 2048
    · exact hfinite q hq hlt d hd0 hd
    let dₙ := d.toNat
    have hdₙ : (dₙ : ℤ) = d := Int.toNat_of_nonneg hd0
    obtain ⟨i, hi, hrem, hiq, hsmall, hbound⟩ := deficit_budget (q := q) (d := dₙ) (by omega) (by omega)
    obtain ⟨A, hcA, hpA⟩ := exists_pureFourDeficit_balancedQuadruples i
    obtain ⟨B, hcB, hpB⟩ := ih (q - 2*i) (by omega) hrem
      (d - (balancedQuadruples i).card) (by omega) (by omega)
    obtain ⟨M, N, _, _, hc, hp⟩ := exists_separatedUnion_add_deficits 0 hpA hpB
    rw [show ((balancedQuadruples i).card : ℤ) + (d - (balancedQuadruples i).card) = d by omega] at hp
    exact ⟨separatedUnion A B M N, by omega, hp⟩

end Fourfold
