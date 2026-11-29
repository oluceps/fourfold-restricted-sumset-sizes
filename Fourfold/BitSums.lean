/-
Released under Apache 2.0 license as described in data/LICENSE.
-/
module

public import Fourfold.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bit masks for restricted sumsets

For each order `j` through four, bit `t` of the corresponding mask records whether
`t` is a sum of `j` distinct points. All points and bit addresses are natural numbers.
-/

@[expose] public section

namespace Fourfold.BitSums

open Finset

/-- The five restricted-sum masks, starting at order zero. -/
@[ext] structure Masks where
  zero : ℕ
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

/-- Read the mask for order `j`. Orders above four read as zero. -/
def Masks.get (masks : Masks) (j : ℕ) : ℕ :=
  match j with
  | 0 => masks.zero
  | 1 => masks.one
  | 2 => masks.two
  | 3 => masks.three
  | 4 => masks.four
  | _ => 0

/-- Only the empty sum occurs before any points have been added. -/
def empty : Masks := ⟨1, 0, 0, 0, 0⟩

/-- Insert a point. Each shifted row uses the masks from before the insertion. -/
def step (masks : Masks) (point : ℕ) : Masks :=
  if masks.one.testBit point then masks
  else
    ⟨masks.zero,
      masks.one ||| (masks.zero <<< point),
      masks.two ||| (masks.one <<< point),
      masks.three ||| (masks.two <<< point),
      masks.four ||| (masks.three <<< point)⟩

/-- Insert all the listed points into an existing set of masks. -/
def extend (masks : Masks) (points : List ℕ) : Masks :=
  points.foldl step masks

/-- Restricted-sum masks for the set of points in a list. -/
def ofList (points : List ℕ) : Masks := extend empty points

/-- Correctness of all five rows relative to the integer sumsets. -/
def Represents (masks : Masks) (points : Finset ℕ) : Prop :=
  ∀ j ≤ 4, ∀ t : ℕ, (masks.get j).testBit t = true ↔ (t : ℤ) ∈ sums j (points.image Int.ofNat)

private theorem sums_nonneg {points : Finset ℕ} {j : ℕ} {x : ℤ}
    (hx : x ∈ sums j (points.image Int.ofNat)) : 0 ≤ x := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
  refine sum_nonneg fun u hu => ?_
  obtain ⟨n, _, rfl⟩ := mem_image.mp ((mem_powersetCard.mp hU).1 hu)
  exact Int.natCast_nonneg n

private theorem shiftLeft_correct {mask : ℕ} {A : Finset ℤ}
    (h : ∀ t : ℕ, mask.testBit t = true ↔ (t : ℤ) ∈ A) (hA : ∀ x ∈ A, 0 ≤ x)
    (point t : ℕ) :
    (mask <<< point).testBit t = true ↔ (t : ℤ) ∈ A.image (Int.ofNat point + ·) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, h, mem_image]
  constructor
  · rintro ⟨hpt, ht⟩
    refine ⟨(t - point : ℕ), ht, ?_⟩
    change (point : ℤ) + (t - point : ℕ) = (t : ℤ)
    omega
  · rintro ⟨x, hx, he⟩
    change (point : ℤ) + x = (t : ℤ) at he
    have hx0 := hA x hx
    have hpt : point ≤ t := by omega
    have he' : ((t - point : ℕ) : ℤ) = x := by omega
    exact ⟨hpt, he'.symm ▸ hx⟩

/-- The starting masks represent the empty set. -/
theorem represents_empty : Represents empty ∅ := by
  intro j hj t
  rcases j with _ | _ | _ | _ | _ | j
  all_goals simp_all [empty, Masks.get, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]

/-- Inserting a point preserves the interpretation of every row. -/
theorem Represents.step {masks : Masks} {points : Finset ℕ} (h : Represents masks points)
    (point : ℕ) : Represents (step masks point) (insert point points) := by
  have hone : masks.one.testBit point = true ↔ point ∈ points := by
    simpa [Masks.get, sums_one] using h 1 (by decide) point
  by_cases hp : point ∈ points
  · simpa [BitSums.step, hone.mpr hp, insert_eq_of_mem hp] using h
  · have hb : masks.one.testBit point = false := Bool.eq_false_of_not_eq_true (hone.not.mpr hp)
    have hz : Int.ofNat point ∉ points.image Int.ofNat := by simpa using hp
    intro j hj t
    cases j with
    | zero => simpa [BitSums.step, hb, Masks.get, sums] using h 0 (by decide) t
    | succ j =>
      have hj' : j ≤ 4 := by omega
      have hget : (BitSums.step masks point).get (j + 1) =
          masks.get (j + 1) ||| (masks.get j <<< point) := by
        rcases j with _ | _ | _ | _ | j <;> simp_all [BitSums.step, Masks.get]
      rw [hget, Nat.testBit_or, Bool.or_eq_true, h _ hj, shiftLeft_correct (h j hj')
        (fun _ hx => sums_nonneg hx), image_insert, sums_insert hz, mem_union]

/-- Extending a starting set of masks represents the union with the new points. -/
theorem Represents.extend {masks : Masks} {points : Finset ℕ} (h : Represents masks points)
    (xs : List ℕ) : Represents (extend masks xs) (points ∪ xs.toFinset) := by
  induction xs generalizing masks points with
  | nil => simpa [BitSums.extend] using h
  | cons x xs ih =>
    simpa [BitSums.extend, union_insert, insert_union] using ih (h.step x)

/-- All rows computed from a list represent its restricted sumsets. -/
theorem represents_ofList (xs : List ℕ) : Represents (ofList xs) xs.toFinset := by
  simpa [ofList] using represents_empty.extend xs

private theorem Represents.eq {a b : Masks} {points : Finset ℕ}
    (ha : Represents a points) (hb : Represents b points) : a = b := by
  have hget (j : ℕ) (hj : j ≤ 4) : a.get j = b.get j := by
    apply Nat.eq_of_testBit_eq
    intro t
    exact Bool.eq_iff_iff.mpr ((ha j hj t).trans (hb j hj t).symm)
  exact Masks.ext (hget 0 (by decide)) (hget 1 (by decide)) (hget 2 (by decide))
    (hget 3 (by decide)) (hget 4 (by decide))

/-- Restricted-sum masks for a finite set of points, computed in its underlying list order. -/
def ofFinset (points : Finset ℕ) : Masks :=
  Quot.liftOn points.val ofList fun xs ys h => by
    have hy := represents_ofList ys
    rw [← List.toFinset_eq_of_perm xs ys h] at hy
    exact (represents_ofList xs).eq hy

/-- All rows computed from a finite set represent its restricted sumsets. -/
theorem represents_ofFinset (points : Finset ℕ) : Represents (ofFinset points) points := by
  obtain ⟨val, hn⟩ := points
  induction val using Quot.inductionOn with
  | h xs =>
    change Represents (ofList xs) (⟨(xs : Multiset ℕ), hn⟩ : Finset ℕ)
    rw [List.toFinset_eq (Multiset.coe_nodup.mp hn)]
    exact represents_ofList xs

/-- Count the set bits of a natural-number mask. -/
def popcount (mask : ℕ) : ℕ := countChunks (findDepth mask mask 0) mask
where
  -- Double the bit-width bound until it covers the mask. The fuel only bounds the recursion.
  findDepth (mask : ℕ) : ℕ → ℕ → ℕ
    | 0, depth => depth
    | fuel + 1, depth =>
      if mask < 2 ^ (8 * 2 ^ depth) then depth else findDepth mask fuel (depth + 1)
  -- Sum adjacent bit counts in parallel within a byte.
  countByte (mask : ℕ) : ℕ :=
    let pairs := (mask &&& 0x55) + ((mask >>> 1) &&& 0x55)
    let nibbles := (pairs &&& 0x33) + ((pairs >>> 2) &&& 0x33)
    (nibbles &&& 0x0F) + (nibbles >>> 4)
  -- Split in half so recursion depth is logarithmic in the bit width.
  countChunks : ℕ → ℕ → ℕ
    | 0, mask => countByte mask
    | depth + 1, mask =>
      if mask < 256 then countByte mask
      else
        let half := 8 * 2 ^ depth
        if mask = 2 ^ (half + half) - 1 then half + half
        else
          let base := 2 ^ half
          countChunks depth (mask % base) + countChunks depth (mask / base)

open popcount (countByte countChunks findDepth)

/-- The set of bit addresses in a mask. -/
def support (mask : ℕ) : Finset ℕ :=
  (range (mask.log2 + 1)).filter fun i => mask.testBit i = true

@[simp] theorem mem_support {mask i : ℕ} : i ∈ support mask ↔ mask.testBit i = true := by
  rw [support, mem_filter, mem_range]
  refine ⟨And.right, fun hb => ⟨?_, hb⟩⟩
  by_contra! h
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le hpow)] at hb
  contradiction

set_option maxRecDepth 4096 in
private theorem countByte_correct_fin : ∀ mask : Fin 256,
    countByte mask.val = ∑ i ∈ range 8, (mask.val.testBit i).toNat := by
  decide +kernel

private theorem countByte_correct {mask : ℕ} (h : mask < 256) :
    countByte mask = ∑ i ∈ range 8, (mask.testBit i).toNat :=
  countByte_correct_fin ⟨mask, h⟩

private theorem sum_bits_split (mask width rest : ℕ) :
    (∑ i ∈ range (width + rest), (mask.testBit i).toNat) =
      (∑ i ∈ range width, ((mask % 2 ^ width).testBit i).toNat) +
      ∑ i ∈ range rest, ((mask >>> width).testBit i).toNat := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  · simp only [Nat.testBit_shiftRight]

private theorem sum_bits_width {mask lo hi : ℕ} (h : mask < 2 ^ lo) (hw : lo ≤ hi) :
    (∑ i ∈ range hi, (mask.testBit i).toNat) = ∑ i ∈ range lo, (mask.testBit i).toNat := by
  have hshift : mask >>> lo = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  simpa [Nat.add_sub_of_le hw, Nat.mod_eq_of_lt h, hshift] using sum_bits_split mask lo (hi - lo)

private theorem sum_bits_full (width : ℕ) :
    (∑ i ∈ range width, ((2 ^ width - 1 : ℕ).testBit i).toNat) = width := by
  calc
    _ = ∑ _ ∈ range width, 1 := sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    _ = width := by simp

private theorem countChunks_correct (depth mask : ℕ) (h : mask < 2 ^ (8 * 2 ^ depth)) :
    countChunks depth mask = ∑ i ∈ range (8 * 2 ^ depth), (mask.testBit i).toNat := by
  induction depth generalizing mask with
  | zero => exact countByte_correct h
  | succ depth ih =>
    let half := 8 * 2 ^ depth
    have hwidth : 8 * 2 ^ (depth + 1) = half + half := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [hwidth] at h ⊢
    rw [countChunks]
    by_cases hbyte : mask < 256
    · rw [ite_eq_left hbyte, countByte_correct hbyte]
      apply (sum_bits_width (lo := 8) hbyte ?_).symm
      exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hbyte]
      change (if mask = 2 ^ (half + half) - 1 then half + half else
        countChunks depth (mask % 2 ^ half) + countChunks depth (mask / 2 ^ half)) = _
      split
      · rename_i hfull
        rw [hfull, sum_bits_full]
      · have hbase : 0 < 2 ^ half := Nat.pow_pos (by decide)
        have hhigh : mask / 2 ^ half < 2 ^ half := by
          rwa [Nat.div_lt_iff_lt_mul hbase, ← pow_add]
        rw [ih _ (Nat.mod_lt _ hbase), ih _ hhigh, ← Nat.shiftRight_eq_div_pow, sum_bits_split]

private theorem findDepth_correct (mask fuel depth : ℕ) (h : mask ≤ fuel + 8 * 2 ^ depth) :
    mask < 2 ^ (8 * 2 ^ findDepth mask fuel depth) := by
  induction fuel generalizing depth with
  | zero =>
    rw [findDepth]
    exact (Nat.zero_add _ ▸ h).trans_lt Nat.lt_two_pow_self
  | succ fuel ih =>
    rw [findDepth]
    split
    · assumption
    · apply ih
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      have hpos : 0 < 8 * 2 ^ depth := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      omega

/-- The executable population count agrees with the cardinality of the bit support. -/
theorem popcount_eq_card_support (mask : ℕ) : popcount mask = (support mask).card := by
  have hbound := findDepth_correct mask mask 0 (Nat.le_add_right _ _)
  have hwidth : mask.log2 + 1 ≤ 8 * 2 ^ findDepth mask mask 0 := by
    by_cases h : mask = 0
    · subst mask
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    · exact (Nat.log2_lt h).mpr hbound
  rw [popcount, countChunks_correct _ _ hbound,
    sum_bits_width Nat.lt_log2_self hwidth, support, card_filter]
  exact sum_congr rfl fun i _ => by cases mask.testBit i <;> rfl

/-- Count a finite set of nonnegative integers by any mask that represents it. -/
theorem card_eq_popcount {A : Finset ℤ} {mask : ℕ} (hA : ∀ x ∈ A, 0 ≤ x)
    (h : ∀ t : ℕ, mask.testBit t = true ↔ (t : ℤ) ∈ A) : A.card = popcount mask := by
  have heq : (support mask).image Int.ofNat = A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact (h t).mp (mem_support.mp ht)
    · intro hx
      have ht : Int.ofNat x.toNat = x := Int.toNat_of_nonneg (hA x hx)
      exact mem_image.mpr ⟨x.toNat, mem_support.mpr ((h _).mpr (ht.symm ▸ hx)), ht⟩
  rw [popcount_eq_card_support, ← heq, card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h)]

/-- Read off the cardinality of any represented restricted sumset. -/
theorem Represents.card_sums {masks : Masks} {points : Finset ℕ} (h : Represents masks points)
    {j : ℕ} (hj : j ≤ 4) : (sums j (points.image Int.ofNat)).card = popcount (masks.get j) :=
  card_eq_popcount (fun _ hx => sums_nonneg hx) (h j hj)

/-- Count restricted sums of the set of points in a list. -/
theorem card_sums_ofList (xs : List ℕ) {j : ℕ} (hj : j ≤ 4) :
    (sums j (xs.toFinset.image Int.ofNat)).card = popcount ((ofList xs).get j) :=
  (represents_ofList xs).card_sums hj

/-- Count restricted sums of a finite set of natural-number points. -/
theorem card_sums_ofFinset (points : Finset ℕ) {j : ℕ} (hj : j ≤ 4) :
    (sums j (points.image Int.ofNat)).card = popcount ((ofFinset points).get j) :=
  (represents_ofFinset points).card_sums hj

/-- Count the addresses common to `higher` and the translate of `lower` by `shift`. -/
def overlapCount (higher lower shift : ℕ) : ℕ := popcount ((higher >>> shift) &&& lower)

/-- The mask of the `width` consecutive addresses beginning at `start`. -/
def interval (start width : ℕ) : ℕ := ((1 <<< width) - 1) <<< start

@[simp] theorem testBit_interval (start width t : ℕ) :
    (interval start width).testBit t = true ↔ start ≤ t ∧ t < start + width := by
  rw [interval, Nat.shiftLeft_eq 1 width, Nat.one_mul, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- The five masks for the block of consecutive points beginning at zero. -/
def block (m : ℕ) : Masks :=
  ⟨1, interval 0 m,
    if 2 ≤ m then interval 1 (2 * (m - 2) + 1) else 0,
    if 3 ≤ m then interval 3 (3 * (m - 3) + 1) else 0,
    if 4 ≤ m then interval 6 (4 * (m - 4) + 1) else 0⟩

/-- The range of naturals below `m` maps to the prescribed block of integers. -/
theorem image_range_eq_block (m : ℕ) : (range m).image Int.ofNat = Fourfold.block (m : ℤ) := by
  ext x
  rw [Fourfold.block, mem_Icc, mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    change 0 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (m : ℤ) - 1
    have := mem_range.mp hn
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨x.toNat, mem_range.mpr ?_, Int.toNat_of_nonneg hlo⟩
    omega

/-- The interval masks represent every restricted sumset of the prescribed block. -/
theorem represents_block (m : ℕ) : Represents (block m) (range m) := by
  by_cases hm : 4 ≤ m
  · have hm' : 4 ≤ (m : ℤ) := by omega
    intro j hj t
    rw [image_range_eq_block]
    rcases j with _ | _ | _ | _ | _ | j
    · simp [block, Masks.get, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · rw [sums_one]
      simp only [block, Masks.get, testBit_interval, Fourfold.block, mem_Icc]
      omega
    · rw [block_two_of_four hm']
      simp [block, Masks.get, show 2 ≤ m by omega]
      omega
    · rw [block_three_of_four hm']
      simp [block, Masks.get, show 3 ≤ m by omega]
      omega
    · rw [block_four_of_four hm']
      simp [block, Masks.get, hm]
      omega
    · omega
  · have hsmall : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have heq : block m = ofList (List.range m) := by
      rcases hsmall with rfl | rfl | rfl | rfl <;> rfl
    have hrange : (List.range m).toFinset = range m := by ext t; simp
    rw [heq, ← hrange]
    exact represents_ofList (List.range m)

/-- Count restricted sums of the consecutive block with the interval masks. -/
theorem card_sums_block (m : ℕ) {j : ℕ} (hj : j ≤ 4) :
    (sums j (Fourfold.block (m : ℤ))).card = popcount ((block m).get j) := by
  rw [← image_range_eq_block]
  exact (represents_block m).card_sums hj

/-- Count the intersection with a shifted lower row using a right shift and bitwise AND. -/
theorem Represents.card_overlap {masks : Masks} {points : Finset ℕ}
    (h : Represents masks points) {j k : ℕ} (hj : j ≤ 4) (hk : k ≤ 4) (shift : ℕ) :
    (sums j (points.image Int.ofNat) ∩
      (sums k (points.image Int.ofNat)).image ((shift : ℤ) + ·)).card =
        overlapCount (masks.get j) (masks.get k) shift := by
  let A := sums j (points.image Int.ofNat)
  let B := sums k (points.image Int.ofNat)
  let overlap := B.filter fun b => (shift : ℤ) + b ∈ A
  have heq : overlap.image ((shift : ℤ) + ·) = A ∩ B.image ((shift : ℤ) + ·) := by
    ext x
    simp only [overlap, mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨b, ⟨hb, ha⟩, rfl⟩
      exact ⟨ha, b, hb, rfl⟩
    · rintro ⟨ha, b, hb, rfl⟩
      exact ⟨b, ⟨hb, ha⟩, rfl⟩
  change (A ∩ B.image ((shift : ℤ) + ·)).card = _
  rw [← heq, card_image_of_injective _ (add_right_injective _), overlapCount]
  apply card_eq_popcount (fun _ hx => sums_nonneg (mem_filter.mp hx).1)
  intro t
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, h j hj, h k hk, Nat.cast_add]
  simp only [mem_filter, and_comm, A]

/-- Inserting a fresh point adds the previous row's size and subtracts its shifted overlap. -/
theorem Represents.card_sums_insert {masks : Masks} {points : Finset ℕ}
    (h : Represents masks points) {j : ℕ} (hj : j + 1 ≤ 4) {point : ℕ} (hp : point ∉ points) :
    (sums (j + 1) ((insert point points).image Int.ofNat)).card =
      popcount (masks.get (j + 1)) + popcount (masks.get j) -
        overlapCount (masks.get (j + 1)) (masks.get j) point := by
  have hj' : j ≤ 4 := by omega
  have hz : Int.ofNat point ∉ points.image Int.ofNat := by simpa using hp
  rw [image_insert, sums_insert hz]
  let A := sums (j + 1) (points.image Int.ofNat)
  let B := sums j (points.image Int.ofNat)
  change (A ∪ B.image ((point : ℤ) + ·)).card = _
  have hu := card_union_add_card_inter A (B.image ((point : ℤ) + ·))
  rw [h.card_overlap hj hj' point, card_image_of_injective _ (add_right_injective _),
    h.card_sums hj, h.card_sums hj'] at hu
  omega

end Fourfold.BitSums
