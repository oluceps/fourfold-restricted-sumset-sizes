module

public import Fourfold.Certificates.DeficitPopcount
public import Fourfold.Certificates.SmallBlockSweep
public import Fourfold.Padding
public import Fourfold.Weighted

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Checking short-block witnesses

Each parent has the block and a list of extra points. A sweep adds one moving
point, then the padding lemma supplies the remaining points. The mask of sizes
from all sweeps must include the layer between consecutive physical caps.
-/

@[expose] public section

namespace Fourfold.SmallBlock

open Finset

/-- A parent with sweep starts and widths. A width of zero checks a single point. -/
structure Parent where
  extras : List ℕ
  sweeps : List (ℕ × ℕ)

def weighted (q : ℕ) (p : BitSums.Masks) (n : ℕ) : ℕ :=
  DeficitCertificate.popcountWide p.four + q * DeficitCertificate.popcountWide p.three +
    Nat.fast_choose q 2 * DeficitCertificate.popcountWide p.two + Nat.fast_choose q 3 * n + Nat.fast_choose q 4

def overlapWide (higher lower u : ℕ) : ℕ :=
  DeficitCertificate.popcountWide ((higher >>> u) &&& lower)

private theorem overlapWide_eq (higher lower u : ℕ) :
    overlapWide higher lower u = BitSums.overlapCount higher lower u :=
  DeficitCertificate.popcountWide_eq _

def losses (q : ℕ) (p : BitSums.Masks) (u : ℕ) : ℕ :=
  overlapWide p.four p.three u +
    (if q = 0 then 0 else q * overlapWide p.three p.two u) +
    (if q ≤ 1 then 0 else Nat.fast_choose q 2 * overlapWide p.two p.one u)

def stable (q : ℕ) (p : BitSums.Masks) (lo width : ℕ) : Bool :=
  constantOverlapStep p.four p.three lo width &&
    ((q == 0 || constantOverlapStep p.three p.two lo width) &&
      (decide (q ≤ 1) || constantOverlapStep p.two p.one lo width))

def affineMask (a b width : ℕ) : ℕ :=
  if a ≤ b then progressionMask a (b - a) (width + 1)
  else progressionMask (a - width * (a - b)) (a - b) (width + 1)

def coverSweep (q first : ℕ) (p : BitSums.Masks) (base : ℕ) (sweep : ℕ × ℕ) : ℕ :=
  let (lo, width) := sweep
  if first ≤ lo then
    let a := base - losses q p lo
    if width = 0 then 1 <<< a
    else if stable q p lo width then
      let b := base - losses q p (lo + 1)
      affineMask a b width
    else 0
  else 0

def unionMasks {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| unionMasks f xs

private theorem unionMasks_bit {α : Type} {f : α → ℕ} {xs : List α} {t : ℕ} :
    (unionMasks f xs).testBit t = true ↔ ∃ x ∈ xs, (f x).testBit t = true := by
  induction xs with
  | nil => simp [unionMasks]
  | cons x xs ih =>
    simp only [unionMasks, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    exact ⟨by rintro (h | ⟨y, hy, h⟩); exacts [⟨x, Or.inl rfl, h⟩, ⟨y, Or.inr hy, h⟩],
      by rintro ⟨y, rfl | hy, h⟩; exacts [Or.inl h, Or.inr ⟨y, hy, h⟩]⟩

def nextFree (m : ℕ) : List ℕ → ℕ
  | [] => m
  | x :: xs => max (x + 1) (nextFree m xs)

def coverParent (r m : ℕ) (parent : Parent) : ℕ :=
  let xs := parent.extras
  if xs.length < r ∧ xs.Nodup ∧ ∀ x ∈ xs, m ≤ x then
    let p := BitSums.extend (BitSums.block m) xs
    let q := r - (xs.length + 1)
    let base := weighted (q + 1) p (m + xs.length)
    unionMasks (coverSweep q (nextFree m xs) p base) parent.sweeps
  else 0

/-- The physical upper bound, as an executable natural number. -/
def upper (r m : ℕ) : ℕ := weighted r (BitSums.block m) m

theorem upper_eq_weight (r m : ℕ) : (upper r m : ℤ) = weight r (block m) := by
  have hc : (block (m : ℤ)).card = m := by
    rw [← BitSums.image_range_eq_block, card_image_of_injective _ Int.ofNat_injective, card_range]
  simp only [upper, weight, weighted, BitSums.card_sums_block _ (show 4 ≤ 4 by decide),
    BitSums.card_sums_block _ (show 3 ≤ 4 by decide), BitSums.card_sums_block _ (show 2 ≤ 4 by decide),
    BitSums.Masks.get, hc, DeficitCertificate.popcountWide_eq, ← Nat.choose_eq_fast_choose,
    Nat.cast_add, Nat.cast_mul]

/-- Check all sizes strictly above the previous physical cap and up to this cap. -/
def checkRow (r m : ℕ) (parents : List Parent) : Bool :=
  let prev := upper (r - 1) (m + 1)
  let wanted := BitSums.interval (prev + 1) (upper r m - prev)
  (unionMasks (coverParent r m) parents &&& wanted) == wanted

/-- Check consecutive rows starting at length `m`. -/
def checkRows (r : ℕ) (m : ℕ) : List (List Parent) → Bool
  | [] => true
  | parents :: rest => checkRow r m parents && checkRows r (m + 1) rest

/-- The targets in a row above the cap for a block of length `m + 1`. -/
def Layer (m r : ℕ) : Prop := ∀ t : ℕ,
  weight (r - 1) (block ((m + 1 : ℕ) : ℤ)) < (t : ℤ) → (t : ℤ) ≤ weight r (block m) →
  ∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums 4 A).card = t

private theorem losses_eq (q : ℕ) (p : BitSums.Masks) (u : ℕ) :
    losses q p u = BitSums.overlapCount p.four p.three u +
      q * BitSums.overlapCount p.three p.two u + q.choose 2 * BitSums.overlapCount p.two p.one u := by
  have h : (if q ≤ 1 then 0 else Nat.fast_choose q 2 * BitSums.overlapCount p.two p.one u) =
      q.choose 2 * BitSums.overlapCount p.two p.one u := by
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega : q < 2), Nat.zero_mul]
    · rw [← Nat.choose_eq_fast_choose]
  by_cases hq : q = 0 <;> simp [losses, overlapWide_eq, h, hq]

private theorem points_nonneg {points : Finset ℕ} {x : ℤ} (h : x ∈ points.image Int.ofNat) : 0 ≤ x := by
  obtain ⟨n, _, rfl⟩ := mem_image.mp h
  exact Int.natCast_nonneg n

private theorem sums_nonneg {points : Finset ℕ} {j : ℕ} {x : ℤ}
    (hx : x ∈ sums j (points.image Int.ofNat)) : 0 ≤ x := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
  exact sum_nonneg fun u hu => points_nonneg ((mem_powersetCard.mp hU).1 hu)

private theorem rowOverlapAffine {p : BitSums.Masks} {points : Finset ℕ} (h : BitSums.Represents p points)
    {j k lo width i : ℕ} (hj : j ≤ 4) (hk : k ≤ 4)
    (hs : constantOverlapStep (p.get j) (p.get k) lo width = true) (hi : i ≤ width) :
    (BitSums.overlapCount (p.get j) (p.get k) (lo + i) : ℤ) =
      BitSums.overlapCount (p.get j) (p.get k) lo + (i : ℤ) *
        ((BitSums.overlapCount (p.get j) (p.get k) (lo + 1) : ℤ) -
          BitSums.overlapCount (p.get j) (p.get k) lo) := by
  simpa only [overlap_eq_card_inter, h.card_overlap hj hk] using
    overlap_affine (h j hj) (h k hk) (fun _ hx => sums_nonneg hx) hs hi

private theorem losses_affine {q : ℕ} {p : BitSums.Masks} {points : Finset ℕ} (h : BitSums.Represents p points)
    {lo width i : ℕ} (hs : stable q p lo width = true) (hi : i ≤ width) :
    (losses q p (lo + i) : ℤ) = losses q p lo + (i : ℤ) *
      ((losses q p (lo + 1) : ℤ) - losses q p lo) := by
  simp only [stable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨h₄, h₃, h₂⟩ := hs
  let f₄ := BitSums.overlapCount p.four p.three
  let f₃ := BitSums.overlapCount p.three p.two
  let f₂ := BitSums.overlapCount p.two p.one
  have e₄ : (f₄ (lo + i) : ℤ) = f₄ lo + (i : ℤ) * ((f₄ (lo + 1) : ℤ) - f₄ lo) :=
    rowOverlapAffine h (j := 4) (k := 3) (by decide) (by decide) h₄ hi
  have e₃ : (q : ℤ) * f₃ (lo + i) = (q : ℤ) * f₃ lo +
      (i : ℤ) * ((q : ℤ) * f₃ (lo + 1) - (q : ℤ) * f₃ lo) := by
    rcases h₃ with rfl | h₃
    · simp
    · have e : (f₃ (lo + i) : ℤ) = f₃ lo + (i : ℤ) * ((f₃ (lo + 1) : ℤ) - f₃ lo) :=
        rowOverlapAffine h (j := 3) (k := 2) (by decide) (by decide) h₃ hi
      rw [e]
      ring
  have e₂ : (q.choose 2 : ℤ) * f₂ (lo + i) = (q.choose 2 : ℤ) * f₂ lo +
      (i : ℤ) * ((q.choose 2 : ℤ) * f₂ (lo + 1) - (q.choose 2 : ℤ) * f₂ lo) := by
    rcases h₂ with h₂ | h₂
    · simp [Nat.choose_eq_zero_of_lt (by omega : q < 2)]
    · have e : (f₂ (lo + i) : ℤ) = f₂ lo + (i : ℤ) * ((f₂ (lo + 1) : ℤ) - f₂ lo) :=
        rowOverlapAffine h (j := 2) (k := 1) (by decide) (by decide) h₂ hi
      rw [e]
      ring
  simp only [losses_eq, Nat.cast_add, Nat.cast_mul]
  change (f₄ (lo + i) : ℤ) + (q : ℤ) * f₃ (lo + i) + (q.choose 2 : ℤ) * f₂ (lo + i) = _
  rw [e₄, e₃, e₂]
  dsimp only [f₄, f₃, f₂]
  ring

private def weightNat (q : ℕ) (A : Finset ℤ) : ℕ :=
  (sums 4 A).card + q * (sums 3 A).card + q.choose 2 * (sums 2 A).card +
    q.choose 3 * A.card + q.choose 4

private theorem cast_weightNat (q : ℕ) (A : Finset ℤ) : (weightNat q A : ℤ) = weight q A := by
  simp only [weightNat, weight, Nat.cast_add, Nat.cast_mul]

private theorem base_eq {q n u : ℕ} {p : BitSums.Masks} {points : Finset ℕ} (h : BitSums.Represents p points)
    (hn : points.card = n) (hu : u ∉ points) :
    weighted (q + 1) p n = weightNat q ((insert u points).image Int.ofNat) + losses q p u := by
  let A := points.image Int.ofNat
  let B := (insert u points).image Int.ofNat
  have hz : (u : ℤ) ∉ A := by simpa [A] using hu
  have hc : B.card = n + 1 := by
    dsimp only [B]
    rw [card_image_of_injective _ Int.ofNat_injective, card_insert_of_notMem hu, hn]
  have h₁ : BitSums.popcount (p.get 1) = n := by
    rw [← h.card_sums (by decide : 1 ≤ 4), sums_one, card_image_of_injective _ Int.ofNat_injective, hn]
  have cardAdd (j : ℕ) (hj : j + 1 ≤ 4) : (sums (j + 1) B).card +
      BitSums.overlapCount (p.get (j + 1)) (p.get j) u =
        BitSums.popcount (p.get (j + 1)) + BitSums.popcount (p.get j) := by
    have e := card_union_add_card_inter (sums (j + 1) A) ((sums j A).image ((u : ℤ) + ·))
    rw [h.card_overlap hj (by omega) u, card_image_of_injective _ (add_right_injective _),
      h.card_sums hj, h.card_sums (by omega : j ≤ 4)] at e
    dsimp only [B]
    rw [image_insert]
    change (sums (j + 1) (insert (u : ℤ) A)).card + _ = _
    rw [sums_insert (j := j) hz]
    exact e
  have e₄ := cardAdd 3 (by decide)
  have e₃ := congrArg (q * ·) (cardAdd 2 (by decide))
  have e₂ := congrArg (q.choose 2 * ·) (cardAdd 1 (by decide))
  rw [h₁] at e₂
  simp only [BitSums.Masks.get, Nat.reduceAdd, Nat.mul_add] at e₄ e₃ e₂
  have h₂ : (q + 1).choose 2 = q + q.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have h₃ : (q + 1).choose 3 = q.choose 2 + q.choose 3 := Nat.choose_succ_succ q 2
  have h₄ : (q + 1).choose 4 = q.choose 3 + q.choose 4 := Nat.choose_succ_succ q 3
  change weighted (q + 1) p n = weightNat q B + losses q p u
  simp only [weighted, weightNat, losses_eq, DeficitCertificate.popcountWide_eq,
    ← Nat.choose_eq_fast_choose, h₂, h₃, h₄,
    Nat.mul_add, Nat.add_mul, Nat.mul_one, hc]
  omega

private theorem affineMask_sound {a b width t : ℕ}
    (hn : 0 ≤ (a : ℤ) + (width : ℤ) * ((b : ℤ) - a))
    (ht : (affineMask a b width).testBit t = true) :
    ∃ i ≤ width, (t : ℤ) = a + (i : ℤ) * ((b : ℤ) - a) := by
  unfold affineMask at ht
  split at ht
  · rename_i hab
    obtain ⟨i, hi, ht⟩ := progressionMask_bit.mp ht
    exact ⟨i, by omega, by rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hab]⟩
  · rename_i hab
    have hba : b ≤ a := by omega
    have hdiff : ((a - b : ℕ) : ℤ) = (a : ℤ) - b := Nat.cast_sub hba
    have hprod : width * (a - b) ≤ a := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul, hdiff]
      have e : (a : ℤ) - (width : ℤ) * ((a : ℤ) - b) = a + (width : ℤ) * ((b : ℤ) - a) := by ring
      omega
    obtain ⟨i, hi, ht⟩ := progressionMask_bit.mp ht
    refine ⟨width - i, by omega, ?_⟩
    rw [ht, Nat.cast_add, Nat.cast_sub hprod, Nat.cast_mul, hdiff, Nat.cast_mul, hdiff,
      Nat.cast_sub (show i ≤ width by omega)]
    ring

private theorem coverSweep_sound {q first n t : ℕ} {p : BitSums.Masks} {points : Finset ℕ}
    (h : BitSums.Represents p points) (hn : points.card = n) (hf : ∀ x ∈ points, x < first)
    {sweep : ℕ × ℕ} (ht : (coverSweep q first p (weighted (q + 1) p n) sweep).testBit t = true) :
    ∃ C : Finset ℤ, C.card = n + 1 + q ∧ points.image Int.ofNat ⊆ C ∧ (sums 4 C).card = t := by
  rcases sweep with ⟨lo, width⟩
  let base := weighted (q + 1) p n
  let value (u : ℕ) := base - losses q p u
  have fresh (u : ℕ) (hu : first ≤ u) : u ∉ points := fun mem => (hf u mem).not_ge hu
  have count (u : ℕ) (hu : first ≤ u) : value u = weightNat q ((insert u points).image Int.ofNat) := by
    dsimp only [value, base]
    rw [base_eq h hn (fresh u hu), Nat.add_sub_cancel]
  have value_cast (u : ℕ) (hu : first ≤ u) : (value u : ℤ) = (base : ℤ) - losses q p u := by
    have e := base_eq (q := q) h hn (fresh u hu)
    exact Nat.cast_sub (by omega)
  have use (u : ℕ) (hu : first ≤ u) (hvalue : value u = t) :
      ∃ C : Finset ℤ, C.card = n + 1 + q ∧ points.image Int.ofNat ⊆ C ∧ (sums 4 C).card = t := by
    let B := (insert u points).image Int.ofNat
    obtain ⟨C, hsub, hc, hs⟩ := exists_padded B (fun _ hx => points_nonneg hx) q
    have hcard : B.card = n + 1 := by
      dsimp only [B]
      rw [card_image_of_injective _ Int.ofNat_injective, card_insert_of_notMem (fresh u hu), hn]
    have hpad : ((sums 4 C).card : ℤ) = weight q B := hs
    rw [← cast_weightNat, ← count u hu, hvalue] at hpad
    exact ⟨C, hcard ▸ hc, (image_subset_image (subset_insert u points)).trans hsub, Int.ofNat_inj.mp hpad⟩
  unfold coverSweep at ht
  dsimp only at ht
  split at ht
  · rename_i hlo
    split at ht
    · apply use lo hlo
      change (1 <<< value lo : ℕ).testBit t = true at ht
      simp only [Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero, Bool.and_eq_true,
        decide_eq_true_eq] at ht
      omega
    · split at ht
      · rename_i hstable
        have aff (i : ℕ) (hi : i ≤ width) : (value (lo + i) : ℤ) = value lo +
            (i : ℤ) * ((value (lo + 1) : ℤ) - value lo) := by
          rw [value_cast (lo + i) (by omega), value_cast (lo + 1) (by omega), value_cast lo hlo,
            losses_affine h hstable hi]
          ring
        have hnonneg : 0 ≤ (value lo : ℤ) + (width : ℤ) * ((value (lo + 1) : ℤ) - value lo) :=
          aff width le_rfl ▸ Int.natCast_nonneg _
        obtain ⟨i, hi, hei⟩ := affineMask_sound hnonneg ht
        exact use (lo + i) (by omega) (Int.ofNat_inj.mp ((aff i hi).trans hei.symm))
      · simp at ht
  · simp at ht

private theorem nextFree_ge (m : ℕ) (xs : List ℕ) : m ≤ nextFree m xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right _ _)

private theorem lt_nextFree {m : ℕ} {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x < nextFree m xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (ih hx).trans_le (le_max_right _ _)

private theorem coverParent_sound {m r t : ℕ} {p : Parent}
    (ht : (coverParent r m p).testBit t = true) :
    ∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums 4 A).card = t := by
  unfold coverParent at ht
  dsimp only at ht
  split at ht
  · rename_i hp
    obtain ⟨hlen, hnodup, hmin⟩ := hp
    obtain ⟨sweep, _, hsweep⟩ := unionMasks_bit.mp ht
    let points := range m ∪ p.extras.toFinset
    have hpoints : points.card = m + p.extras.length := by
      have hdis : Disjoint (range m) p.extras.toFinset := by
        exact disjoint_left.mpr fun x ha hb => ((mem_range.mp ha).not_ge (hmin x (List.mem_toFinset.mp hb)))
      dsimp only [points]
      rw [card_union_of_disjoint hdis, card_range, List.toFinset_card_of_nodup hnodup]
    have hfresh : ∀ x ∈ points, x < nextFree m p.extras := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (mem_range.mp hx).trans_le (nextFree_ge m _)
      · exact lt_nextFree (List.mem_toFinset.mp hx)
    obtain ⟨A, hcard, hsub, hs⟩ :=
      coverSweep_sound ((BitSums.represents_block m).extend p.extras) hpoints hfresh hsweep
    refine ⟨A, by omega, ?_, hs⟩
    rw [← BitSums.image_range_eq_block]
    exact (image_subset_image subset_union_left).trans hsub
  · simp at ht

/-- A passing row supplies every witness above its previous cap. -/
theorem checkRow_sound {r m : ℕ} {parents : List Parent} (h : checkRow r m parents = true) :
    Layer m r := by
  intro t hlo hhi
  let prev := upper (r - 1) (m + 1)
  have hlo' : prev < t := Int.ofNat_lt.mp ((upper_eq_weight _ _).trans_lt hlo)
  have hhi' : t ≤ upper r m := Int.ofNat_le.mp (hhi.trans_eq (upper_eq_weight _ _).symm)
  let wanted := BitSums.interval (prev + 1) (upper r m - prev)
  have hw : wanted.testBit t = true := (BitSums.testBit_interval _ _ _).mpr ⟨by omega, by omega⟩
  have hm := congrArg (fun x : ℕ => x.testBit t) (beq_iff_eq.mp h)
  change (unionMasks (coverParent r m) parents &&& wanted).testBit t = wanted.testBit t at hm
  rw [Nat.testBit_and, hw, Bool.and_true] at hm
  obtain ⟨parent, _, ht⟩ := unionMasks_bit.mp hm
  exact coverParent_sound ht

/-- Read a checked row from the consecutive list. -/
theorem checkRows_sound {r m : ℕ} {rows : List (List Parent)} (h : checkRows r m rows = true)
    {i : ℕ} (hi : i < rows.length) : Layer (m + i) r := by
  induction rows generalizing m i with
  | nil => simp at hi
  | cons parents rest ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using checkRow_sound h.1
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih h.2 (i := i) (by simpa using hi)

/-- Use the block length directly to index a consecutive batch. -/
theorem checkRows_range {r start m : ℕ} {rows : List (List Parent)}
    (h : checkRows r start rows = true) (hlo : start ≤ m) (hhi : m < start + rows.length) :
    Layer m r := by
  have h' := checkRows_sound h (i := m - start) (by omega)
  rwa [Nat.add_sub_of_le hlo] at h'

end Fourfold.SmallBlock
