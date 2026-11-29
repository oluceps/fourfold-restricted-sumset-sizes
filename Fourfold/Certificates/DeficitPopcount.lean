module

public import Fourfold.BitSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq

/-!
# Population counts by modular reduction

Group bits by address modulo a word width `w`. The bits in one column are
base-`2^w` digits, each zero or one. Reduction modulo `2^w - 1` returns their
sum when the number of words is less than that modulus.
-/

@[expose] public section

namespace Fourfold.DeficitCertificate

open Finset

/-- A mask with one bit at the start of each of `groups` words of width `width`. -/
def columnMask (width groups : ℕ) : ℕ :=
  ((1 <<< (width * groups)) - 1) / ((1 <<< width) - 1)

private theorem columnMask_eq_sum {width : ℕ} (hw : 0 < width) (groups : ℕ) :
    columnMask width groups = ∑ i ∈ range groups, (2 ^ width : ℕ) ^ i := by
  have hbase : 2 ≤ (2 : ℕ) ^ width := Nat.one_lt_two_pow hw.ne'
  rw [Nat.geomSum_eq hbase, ← pow_mul]
  simp only [columnMask, Nat.shiftLeft_eq, Nat.one_mul]

private theorem columnMask_succ {width : ℕ} (hw : 0 < width) (groups : ℕ) :
    columnMask width (groups + 1) = 1 + 2 ^ width * columnMask width groups := by
  simp only [columnMask_eq_sum hw, sum_range_succ', pow_succ', pow_zero, ← mul_sum]
  exact Nat.add_comm _ _

private theorem column_low {width : ℕ} (hw : 0 < width) (mask groups : ℕ) :
    (mask &&& columnMask width (groups + 1)) % 2 ^ width = mask % 2 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.land_assoc, Nat.and_two_pow_sub_one_eq_mod,
    columnMask_succ hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')]
  exact Nat.and_two_pow_sub_one_eq_mod mask 1

private theorem column_high {width : ℕ} (hw : 0 < width) (mask groups : ℕ) :
    (mask &&& columnMask width (groups + 1)) / 2 ^ width =
      (mask >>> width) &&& columnMask width groups := by
  have hshift : columnMask width (groups + 1) >>> width = columnMask width groups := by
    rw [Nat.shiftRight_eq_div_pow, columnMask_succ hw,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt (Nat.one_lt_two_pow hw.ne'), Nat.zero_add]
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, hshift]

private theorem mod_two_eq_bit (mask : ℕ) : mask % 2 = (mask.testBit 0).toNat := by
  cases h : mask.testBit 0
  · exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr h
  · exact Nat.mod_two_eq_one_iff_testBit_zero.mpr h

private theorem base_mod {width : ℕ} (hw : 0 < width) : 2 ^ width ≡ 1 [MOD 2 ^ width - 1] := by
  have hzero : 2 ^ width - 1 ≡ 0 [MOD 2 ^ width - 1] := by simp [Nat.ModEq]
  have hle : 1 ≤ (2 : ℕ) ^ width := (Nat.one_lt_two_pow hw.ne').le
  simpa only [Nat.add_sub_of_le hle, add_zero] using (Nat.ModEq.refl 1).add hzero

private theorem column_mod {width : ℕ} (hw : 0 < width) (mask groups : ℕ) :
    (mask &&& columnMask width groups) ≡ (∑ i ∈ range groups, (mask.testBit (width * i)).toNat)
      [MOD 2 ^ width - 1] := by
  induction groups generalizing mask with
  | zero => simp [columnMask, Nat.ModEq]
  | succ groups ih =>
    rw [← Nat.mod_add_div (mask &&& columnMask width (groups + 1)) (2 ^ width),
      column_low hw, column_high hw, mod_two_eq_bit, sum_range_succ', Nat.mul_zero]
    have h := (Nat.ModEq.refl ((mask.testBit 0).toNat)).add ((base_mod hw).mul (ih (mask >>> width)))
    simpa only [one_mul, Nat.testBit_shiftRight, Nat.mul_succ, Nat.add_comm] using h

private theorem column_count {width : ℕ} (hw : 0 < width) (mask : ℕ) {groups : ℕ}
    (hg : groups < 2 ^ width - 1) :
    (mask &&& columnMask width groups) % (2 ^ width - 1) =
      ∑ i ∈ range groups, (mask.testBit (width * i)).toNat := by
  have hle : (∑ i ∈ range groups, (mask.testBit (width * i)).toNat) ≤ groups := by
    calc
      _ ≤ ∑ _ ∈ range groups, (1 : ℕ) :=
        sum_le_sum fun i _ => by cases mask.testBit (width * i) <;> decide
      _ = groups := by simp
  exact Eq.trans (column_mod hw mask groups) (Nat.mod_eq_of_lt (hle.trans_lt hg))

private theorem sum_bits_grouped (mask width groups : ℕ) :
    (∑ i ∈ range (width * groups), (mask.testBit i).toNat) =
      ∑ j ∈ range width, ∑ i ∈ range groups, (mask.testBit (width * i + j)).toNat := by
  induction groups with
  | zero => simp
  | succ groups ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (sum_range_succ _ _).symm

private theorem popcount_eq_sum {mask width : ℕ} (h : mask < 2 ^ width) :
    BitSums.popcount mask = ∑ i ∈ range width, (mask.testBit i).toNat := by
  have hs : BitSums.support mask = (range width).filter (fun i => mask.testBit i = true) := by
    ext i
    rw [BitSums.mem_support, mem_filter, mem_range]
    refine ⟨fun hb => ⟨?_, hb⟩, And.right⟩
    by_contra! hi
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hi))] at hb
    contradiction
  rw [BitSums.popcount_eq_card_support, hs, card_filter]
  exact sum_congr rfl fun i _ => by cases mask.testBit i <;> rfl

/-- Count a bounded mask using one modular reduction per column. -/
def popcountColumns (mask width groups : ℕ) : ℕ :=
  let columns := columnMask width groups
  let modulus := (1 <<< width) - 1
  ∑ j ∈ range width, (((mask >>> j) &&& columns) % modulus)

/-- The modular computation counts all set bits when the mask fits and each column sum fits. -/
theorem popcountColumns_eq {mask width groups : ℕ} (hw : 0 < width)
    (hfit : mask < 2 ^ (width * groups)) (hgroups : groups < 2 ^ width - 1) :
    popcountColumns mask width groups = BitSums.popcount mask := by
  simp only [popcountColumns, Nat.shiftLeft_eq, Nat.one_mul]
  rw [popcount_eq_sum hfit, sum_bits_grouped]
  exact sum_congr rfl fun j _ => by
    rw [column_count hw (mask >>> j) hgroups]
    simp only [Nat.testBit_shiftRight, Nat.add_comm j]

/-- Find a word size and count the bits using the column formula. The search tests powers of
  two directly, and falls back to `BitSums.popcount` for masks beyond the search range. -/
def popcountWide (mask : ℕ) : ℕ := seek mask 24 0
where
  seek (mask : ℕ) : ℕ → ℕ → ℕ
    | 0, _ => BitSums.popcount mask
    | fuel + 1, depth =>
      let width := depth + 2
      let groups := 1 <<< depth
      if mask < 1 <<< (width * groups) then popcountColumns mask width groups
      else seek mask fuel (depth + 1)

private theorem seek_eq (mask fuel depth : ℕ) :
    popcountWide.seek mask fuel depth = BitSums.popcount mask := by
  induction fuel generalizing depth with
  | zero => rfl
  | succ fuel ih =>
    rw [popcountWide.seek]
    split
    · rename_i h
      apply popcountColumns_eq (by omega)
      · simpa only [Nat.shiftLeft_eq, Nat.one_mul] using h
      · rw [Nat.shiftLeft_eq, Nat.one_mul, pow_add]
        have hp : 0 < (2 : ℕ) ^ depth := Nat.pow_pos (by decide)
        change 2 ^ depth < 2 ^ depth * 4 - 1
        omega
    · exact ih _

/-- The wide computation agrees with the general population count. -/
theorem popcountWide_eq (mask : ℕ) : popcountWide mask = BitSums.popcount mask := seek_eq mask 24 0

end Fourfold.DeficitCertificate
