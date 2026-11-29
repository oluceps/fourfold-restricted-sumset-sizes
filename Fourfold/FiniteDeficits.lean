module

public import Fourfold.Deficit
import Fourfold.Certificates.DeficitSmall
import Fourfold.Certificates.DeficitLadder

/-!
# Pure four-deficit witnesses for finite budgets

The checked small rows cover the required deficits below 60 and the interval
through 13856 at budget 60. Repeated interval joins with the 37-point row
reach the base for the 53-point row at budget 282. Each ladder bound is
checked at the largest budget supported by the same number of copies.
-/

public section

namespace Fourfold

open DeficitCertificate

private theorem ladder_covers {start top cost deficit steps q : ℕ} (hstart : Covers start top)
    (hrow : HasDeficit cost deficit) (hgap : deficit ≤ top + 1) (hcost : 0 < cost)
    (hbound : ∀ k : Fin steps,
      (start + (k.val + 1) * cost).choose 2 ≤ top + k.val * deficit)
    (hq : start ≤ q) (hqlt : q < start + steps * cost) : Covers q ((q + 1).choose 2) := by
  let k := (q - start) / cost
  have hk : k < steps := (Nat.div_lt_iff_lt_mul hcost).2 (by omega)
  have hspent : start + k * cost ≤ q := by
    have hmul : k * cost ≤ q - start := Nat.div_mul_le_self (q - start) cost
    omega
  have hnext : q + 1 ≤ start + (k + 1) * cost := by
    have hmul : q - start < (k + 1) * cost :=
      (Nat.div_lt_iff_lt_mul hcost).1 (Nat.lt_succ_self k)
    omega
  have hle := (Nat.choose_le_choose 2 hnext).trans (hbound ⟨k, hk⟩)
  intro d hd
  exact ((hstart.repeat hrow hgap k) d (hd.trans hle)).mono hspent

private theorem first_ladder_bounds : ∀ k : Fin 6,
    (60 + (k.val + 1) * 37).choose 2 ≤ 13856 + k.val * 13857 := by
  simp only [Nat.choose_two_right]
  decide +kernel

private theorem second_ladder_bounds : ∀ k : Fin 34,
    (282 + (k.val + 1) * 53).choose 2 ≤ 96998 + k.val * 89658 := by
  simp only [Nat.choose_two_right]
  decide +kernel

private theorem covers_finite {q : ℕ} (hq : 17 ≤ q) (hlt : q < 2048) :
    Covers q ((q + 1).choose 2) := by
  by_cases hsmall : q < 60
  · exact covers_small hq hsmall
  by_cases hfirst : q < 282
  · exact ladder_covers covers_60 ladder37_sound (by decide) (by decide) first_ladder_bounds
      (by omega) hfirst
  have hbase : Covers 282 96998 := covers_60.repeat ladder37_sound (by decide) 6
  have hupper : q < 282 + 34 * 53 := by omega
  exact ladder_covers hbase ladder53_sound (by decide) (by decide) second_ladder_bounds
    (by omega) hupper

/-- The finite range of `PureFourDeficitThreshold`, for all budgets from 17 through 2047. -/
theorem pureFourDeficitThreshold_finite (q : ℕ) (hq : 17 ≤ q) (hlt : q < 2048)
    (d : ℤ) (hd : 0 ≤ d) (hdu : d ≤ ((q + 1).choose 2 : ℤ)) :
    ∃ G : Finset ℤ, G.card = q ∧ PureFourDeficit G d := by
  have hd' : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  obtain ⟨G, hG, hdef⟩ := covers_finite hq hlt d.toNat (by omega)
  exact ⟨G, hG, hd' ▸ hdef⟩

end Fourfold
