module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pair encoding by radix digits

For subsets of at most four points, the units digit records the sum of the row indices
of the true points. The next digit counts the true points, and the higher digits count
the points in each row.
-/

@[expose] public section

namespace Fourfold

open Finset

/-- The two points in each row with index less than `h`. -/
def rowUniverse (h : ℕ) : Finset (ℕ × Bool) :=
  range h ×ˢ (univ : Finset Bool)

@[simp] theorem mem_rowUniverse {h : ℕ} {p : ℕ × Bool} : p ∈ rowUniverse h ↔ p.1 < h := by
  simp [rowUniverse]

/-- A radix large enough to avoid carries in sums of up to four points. -/
def rowRadix (h : ℕ) : ℕ := 4 * h + 5

/-- Encode a point by its row power and the contribution from its Boolean coordinate. -/
def rowCode (h : ℕ) (p : ℕ × Bool) : ℤ :=
  ((rowRadix h ^ (p.1 + 2) + (if p.2 then rowRadix h + p.1 else 0) : ℕ) : ℤ)

private theorem radix_step {R a b x y : ℕ} (hR : 0 < R) (ha : a < R) (hb : b < R) :
    a + R * x = b + R * y ↔ a = b ∧ x = y := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
        congrArg (· % R) heq
    · simpa only [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
        zero_add] using congrArg (· / R) heq
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem radix_sum_eq_iff {R n : ℕ} (hR : 0 < R) {a b : ℕ → ℕ}
    (ha : ∀ i < n, a i < R) (hb : ∀ i < n, b i < R) :
    (∑ i ∈ range n, a i * R ^ i) = (∑ i ∈ range n, b i * R ^ i) ↔
      ∀ i < n, a i = b i := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have step (f : ℕ → ℕ) :
        (∑ i ∈ range (n + 1), f i * R ^ i) =
          f 0 + R * ∑ i ∈ range n, f (i + 1) * R ^ i := by
      rw [sum_range_succ', add_comm]
      simp only [pow_zero, mul_one, mul_sum, pow_succ']
      congr 1
      exact sum_congr rfl fun _ _ => by ac_rfl
    rw [step a, step b, radix_step hR (ha 0 (Nat.zero_lt_succ n)) (hb 0 (Nat.zero_lt_succ n)),
      ih (a := fun i => a (i + 1)) (b := fun i => b (i + 1))
        (fun i hi => ha (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hb (i + 1) (Nat.succ_lt_succ hi)),
      Nat.forall_lt_succ_left]

private theorem sum_rowCode_eq_radix {h : ℕ} {U : Finset (ℕ × Bool)} (hU : U ⊆ rowUniverse h) :
    let R := rowRadix h
    (∑ p ∈ U, rowCode h p) =
      ((∑ p ∈ U, if p.2 then p.1 else 0) +
        R * ((U.filter fun p => p.2 = true).card +
          R * ∑ i ∈ range h, (U.filter fun p => p.1 = i).card * R ^ i) : ℕ) := by
  let R := rowRadix h
  simp only [rowCode, ← Nat.cast_sum, Int.ofNat_inj]
  have hrows : (∑ p ∈ U, R ^ p.1) =
      ∑ i ∈ range h, (U.filter fun p => p.1 = i).card * R ^ i := by
    have hrow (p : ℕ × Bool) (hp : p ∈ U) : p.1 ∈ range h :=
      mem_range.mpr (mem_rowUniverse.mp (hU hp))
    simpa only [sum_const, Nat.nsmul_eq_mul] using
      (sum_fiberwise_of_maps_to' (g := Prod.fst) hrow (fun i => R ^ i)).symm
  have hhigh : (∑ p ∈ U, R ^ (p.1 + 2)) = R * (R * ∑ p ∈ U, R ^ p.1) := by
    simp only [mul_sum, pow_succ']
  have htrue : (∑ p ∈ U, if p.2 then R + p.1 else 0) =
      R * (U.filter fun p => p.2 = true).card + ∑ p ∈ U, if p.2 then p.1 else 0 := by
    rw [← sum_filter, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_comm _ R, sum_filter]
  change (∑ p ∈ U, (R ^ (p.1 + 2) + (if p.2 then R + p.1 else 0))) = _
  rw [sum_add_distrib, hhigh, hrows, htrue, Nat.mul_add]
  ac_rfl

/-- Two sums of at most four codes agree exactly when all row counts, the true count,
and the sum of the true points' row indices agree. -/
theorem sum_rowCode_eq_iff {h : ℕ} {U V : Finset (ℕ × Bool)}
    (hU : U ⊆ rowUniverse h) (hV : V ⊆ rowUniverse h)
    (hUcard : U.card ≤ 4) (hVcard : V.card ≤ 4) :
    (∑ p ∈ U, rowCode h p) = (∑ p ∈ V, rowCode h p) ↔
      (∀ i : ℕ, (U.filter fun p => p.1 = i).card = (V.filter fun p => p.1 = i).card) ∧
      (U.filter fun p => p.2 = true).card = (V.filter fun p => p.2 = true).card ∧
      (∑ p ∈ U, if p.2 then p.1 else 0) = (∑ p ∈ V, if p.2 then p.1 else 0) := by
  have hR : 0 < rowRadix h := by simp [rowRadix]
  have hcount (W : Finset (ℕ × Bool)) (hWcard : W.card ≤ 4)
      (P : ℕ × Bool → Prop) [DecidablePred P] : (W.filter P).card < rowRadix h :=
    ((card_filter_le W P).trans hWcard).trans_lt (by unfold rowRadix; omega)
  have hsum {W : Finset (ℕ × Bool)} (hW : W ⊆ rowUniverse h) (hWcard : W.card ≤ 4) :
      (∑ p ∈ W, if p.2 then p.1 else 0) < rowRadix h := by
    calc
      (∑ p ∈ W, if p.2 then p.1 else 0) ≤ ∑ _p ∈ W, h := sum_le_sum fun p hp => by
        have hi := mem_rowUniverse.mp (hW hp)
        split <;> omega
      _ = W.card * h := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ 4 * h := Nat.mul_le_mul_right h hWcard
      _ < rowRadix h := by simp [rowRadix]
  simp only [sum_rowCode_eq_radix hU, sum_rowCode_eq_radix hV, Int.ofNat_inj,
    radix_step hR (hsum hU hUcard) (hsum hV hVcard),
    radix_step hR (hcount U hUcard (fun p => p.2 = true)) (hcount V hVcard (fun p => p.2 = true)),
    radix_sum_eq_iff hR (fun i _ => hcount U hUcard (fun p => p.1 = i))
      (fun i _ => hcount V hVcard (fun p => p.1 = i))]
  constructor
  · rintro ⟨hindex, htrue, hrows⟩
    refine ⟨fun i => ?_, htrue, hindex⟩
    by_cases hi : i < h
    · exact hrows i hi
    · have hempty {W : Finset (ℕ × Bool)} (hW : W ⊆ rowUniverse h) :
          W.filter (fun p => p.1 = i) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp hpi
        have := mem_rowUniverse.mp (hW hp)
        omega
      rw [hempty hU, hempty hV]
  · rintro ⟨hrows, htrue, hindex⟩
    exact ⟨hindex, htrue, fun i _ => hrows i⟩

/-- The codes of distinct points in the row universe are distinct. -/
theorem rowCode_injOn (h : ℕ) : Set.InjOn (rowCode h) (↑(rowUniverse h) : Set (ℕ × Bool)) := by
  intro p hp q hq heq
  obtain ⟨hrows, htrue, _⟩ := (sum_rowCode_eq_iff
    (singleton_subset_iff.mpr (mem_coe.mp hp)) (singleton_subset_iff.mpr (mem_coe.mp hq))
    (by simp) (by simp)).mp (by simpa only [sum_singleton] using heq)
  refine Prod.ext ?_ ?_
  · by_contra hne
    have hrow := hrows p.1
    simp [filter_singleton, Ne.symm hne] at hrow
  · cases hp₂ : p.2 <;> cases hq₂ : q.2 <;> simp [filter_singleton, hp₂, hq₂] at htrue ⊢

end Fourfold
