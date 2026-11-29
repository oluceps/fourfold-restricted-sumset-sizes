module

public import Fourfold.BitSums
public import Mathlib.Data.Nat.BinaryRec

/-!
# Affine sweeps of a last point

When the translate of a finite set moves by one, its intersection count changes
only at the boundary of the translated set. We check that the fixed set is
constant over every interval traversed by such a boundary. This certifies an
arithmetic progression of counts from just the first two counts in the range.
-/

@[expose] public section

namespace Fourfold.SmallBlock

open Finset

private theorem shift_bit {bits shift addr : ℕ} :
    (bits <<< shift).testBit addr = true ↔ ∃ i, bits.testBit i = true ∧ addr = i + shift := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hb⟩
    exact ⟨addr - shift, hb, by omega⟩
  · rintro ⟨i, hb, rfl⟩
    exact ⟨by omega, by simpa using hb⟩

/-- Union of `count` copies of a mask at shifts `0, step, …`. -/
def repeatMask (bits step count : ℕ) : ℕ :=
  Nat.binaryRec 0 (fun odd n x =>
    let twice := x ||| (x <<< (n * step))
    if odd then twice ||| (bits <<< ((2 * n) * step)) else twice) count

theorem repeatMask_bit {bits step count addr : ℕ} :
    (repeatMask bits step count).testBit addr = true ↔
      ∃ i < count, ∃ j, bits.testBit j = true ∧ addr = j + i * step := by
  induction count using Nat.binaryRec generalizing addr with
  | zero => simp [repeatMask]
  | bit odd n ih =>
    have eq : repeatMask bits step (n.bit odd) =
        let x := repeatMask bits step n
        let twice := x ||| (x <<< (n * step))
        if odd then twice ||| (bits <<< ((2 * n) * step)) else twice := by
      unfold repeatMask
      rw [Nat.binaryRec_eq odd n (Or.inl (by simp))]
    rw [eq]
    dsimp only
    have twice : ((repeatMask bits step n) ||| ((repeatMask bits step n) <<< (n * step))).testBit addr = true ↔
        ∃ i < 2 * n, ∃ j, bits.testBit j = true ∧ addr = j + i * step := by
      rw [Nat.testBit_or, Bool.or_eq_true, ih, shift_bit]
      constructor
      · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact ⟨i, by omega, j, hj, rfl⟩
        · obtain ⟨i, hi, j, hj, rfl⟩ := ih.mp hk
          exact ⟨i + n, by omega, j, hj, by rw [Nat.add_mul, Nat.add_assoc]⟩
      · rintro ⟨i, hi, j, hj, rfl⟩
        by_cases h : i < n
        · exact Or.inl ⟨i, h, j, hj, rfl⟩
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
          exact Or.inr ⟨j + k * step, ih.mpr ⟨k, by omega, j, hj, rfl⟩,
            by rw [Nat.add_mul, Nat.add_assoc]⟩
    cases odd with
    | false => simpa [Nat.bit_val] using twice
    | true =>
      simp only [ite_true]
      rw [Nat.testBit_or, Bool.or_eq_true, twice, shift_bit, Nat.bit_val]
      simp only [Bool.toNat_true]
      constructor
      · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨i, by omega, j, hj, rfl⟩
        · exact ⟨2 * n, by omega, j, hj, rfl⟩
      · rintro ⟨i, hi, j, hj, rfl⟩
        by_cases h : i < 2 * n
        · exact Or.inl ⟨i, h, j, hj, rfl⟩
        · have : i = 2 * n := by omega
          subst i
          exact Or.inr ⟨j, hj, rfl⟩

/-- The progression with `count` terms starting at `first`. -/
def progressionMask (first step count : ℕ) : ℕ :=
  if step = 0 then (if count = 0 then 0 else 1 <<< first)
  else if step = 1 then BitSums.interval first count else repeatMask (1 <<< first) step count

theorem progressionMask_bit {first step count addr : ℕ} :
    (progressionMask first step count).testBit addr = true ↔
      ∃ i < count, addr = first + i * step := by
  unfold progressionMask
  split
  · rename_i h
    subst step
    by_cases h : count = 0
    · simp [h]
    · simp only [h, ite_false, shift_bit, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.mul_zero]
      constructor
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨0, Nat.pos_of_ne_zero h, by simp⟩
      · rintro ⟨_, _, rfl⟩
        exact ⟨0, rfl, by simp⟩
  · split
    · rename_i h
      subst step
      rw [BitSums.testBit_interval]
      constructor
      · rintro ⟨hlo, hhi⟩
        exact ⟨addr - first, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    · simp only [repeatMask_bit, shift_bit, Nat.testBit_one_eq_true_iff_self_eq_zero]
      simp

/-- Every boundary of the lower mask sees constant membership in the higher mask
    as the derivative moves through `low, …, low + width - 1`. -/
def constantOverlapStep (higher lower low width : ℕ) : Bool :=
  if width ≤ 1 then true else
    (((higher ^^^ (higher >>> 1)) >>> low) &&&
      repeatMask (lower ^^^ (lower <<< 1)) 1 (width - 1)) == 0

private theorem constantBit {a b low width s i : ℕ}
    (h : constantOverlapStep a b low width = true) (hs : low ≤ s) (ht : s + 1 < low + width)
    (hi : (b ^^^ (b <<< 1)).testBit i = true) :
    a.testBit (s + i + 1) = a.testBit (s + i) := by
  have hw : ¬ width ≤ 1 := by omega
  simp only [constantOverlapStep, hw, ite_false] at h
  have hmask := congrArg (fun x : ℕ => x.testBit (i + (s - low))) (beq_iff_eq.mp h)
  have hrep : (repeatMask (b ^^^ (b <<< 1)) 1 (width - 1)).testBit (i + (s - low)) = true :=
    repeatMask_bit.mpr ⟨s - low, by omega, i, hi, by simp⟩
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, hrep,
    Bool.and_true, Nat.zero_testBit] at hmask
  rw [show low + (i + (s - low)) = s + i by omega, show 1 + (s + i) = s + i + 1 by omega] at hmask
  cases h₁ : a.testBit (s + i) <;> cases h₂ : a.testBit (s + i + 1) <;> simp_all

/-- Count points of `T` which, after translating by `u`, belong to `S`. -/
def overlap (S T : Finset ℤ) (u : ℕ) : ℕ := (T.filter fun x => (u : ℤ) + x ∈ S).card

theorem overlap_eq_card_inter (S T : Finset ℤ) (u : ℕ) :
    overlap S T u = (S ∩ T.image ((u : ℤ) + ·)).card := by
  have eq : (T.filter fun x => (u : ℤ) + x ∈ S).image ((u : ℤ) + ·) =
      S ∩ T.image ((u : ℤ) + ·) := by
    ext x
    simp only [mem_image, mem_filter, mem_inter]
    constructor
    · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
      exact ⟨hs, y, hy, rfl⟩
    · rintro ⟨hs, y, hy, rfl⟩
      exact ⟨y, ⟨hy, hs⟩, rfl⟩
  rw [← eq, card_image_of_injective _ (add_right_injective _), overlap]

private theorem overlap_step (S T : Finset ℤ) (u : ℕ) :
    (overlap S T (u + 1) : ℤ) - overlap S T u =
      (overlap S (T.image (1 + ·) \ T) u : ℤ) - overlap S (T \ T.image (1 + ·)) u := by
  let p (x : ℤ) := (u : ℤ) + x ∈ S
  let U := (T.image (1 + ·)).filter p
  let V := T.filter p
  have h₁ : U.card = overlap S T (u + 1) := by
    have eq : U = (T.filter fun x => ((u + 1 : ℕ) : ℤ) + x ∈ S).image (1 + ·) := by
      ext x
      simp only [U, p, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hs⟩
        exact ⟨y, ⟨hy, by simpa [Nat.cast_add, add_assoc] using hs⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by simpa [Nat.cast_add, add_assoc] using hs⟩
    rw [eq, card_image_of_injective _ (add_right_injective _), overlap]
  have h₂ : U \ V = (T.image (1 + ·) \ T).filter p := by
    ext x
    simp only [U, V, mem_filter, mem_sdiff]
    tauto
  have h₃ : V \ U = (T \ T.image (1 + ·)).filter p := by
    ext x
    simp only [U, V, mem_filter, mem_sdiff]
    tauto
  have hc₁ := card_sdiff_add_card_inter U V
  have hc₂ := card_sdiff_add_card_inter V U
  rw [h₂, h₁] at hc₁
  rw [h₃, inter_comm V U] at hc₂
  change overlap S (T.image (1 + ·) \ T) u + (U ∩ V).card = _ at hc₁
  change overlap S (T \ T.image (1 + ·)) u + (U ∩ V).card = overlap S T u at hc₂
  omega

private theorem boundary_bit {b : ℕ} {T : Finset ℤ} (hn : ∀ x ∈ T, 0 ≤ x)
    (hT : ∀ x : ℕ, b.testBit x = true ↔ (x : ℤ) ∈ T) {i : ℕ}
    (hi : (i : ℤ) ∈ T.image (1 + ·) \ T ∨ (i : ℤ) ∈ T \ T.image (1 + ·)) :
    (b ^^^ (b <<< 1)).testBit i = true := by
  have h' : (b <<< 1).testBit i = true ↔ (i : ℤ) ∈ T.image (1 + ·) := by
    rw [shift_bit, mem_image]
    constructor
    · rintro ⟨n, hn', rfl⟩
      exact ⟨n, (hT _).mp hn', by push_cast; omega⟩
    · rintro ⟨x, hx, he⟩
      have hnx : 0 ≤ x := hn _ hx
      have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hnx
      refine ⟨x.toNat, (hT _).mpr (hcast ▸ hx), by omega⟩
  simp only [mem_sdiff] at hi
  rw [← hT i, ← h'] at hi
  rw [Nat.testBit_xor]
  generalize b.testBit i = x at hi ⊢
  generalize (b <<< 1).testBit i = y at hi ⊢
  cases x <;> cases y <;> simp_all

private theorem diff_consecutive {a b low width s : ℕ} {S T : Finset ℤ}
    (ha : ∀ x : ℕ, a.testBit x = true ↔ (x : ℤ) ∈ S)
    (hb : ∀ x : ℕ, b.testBit x = true ↔ (x : ℤ) ∈ T) (hn : ∀ x ∈ T, 0 ≤ x)
    (h : constantOverlapStep a b low width = true) (hs : low ≤ s) (ht : s + 1 < low + width) :
    (overlap S T (s + 2) : ℤ) - overlap S T (s + 1) =
      (overlap S T (s + 1) : ℤ) - overlap S T s := by
  have stable (C : Finset ℤ) (hC : ∀ x ∈ C,
      x ∈ T.image (1 + ·) \ T ∨ x ∈ T \ T.image (1 + ·)) :
      overlap S C (s + 1) = overlap S C s := by
    unfold overlap
    congr 1
    ext x
    simp only [mem_filter]
    apply and_congr_right
    intro hx
    have h' := hC _ hx
    have hx₀ : 0 ≤ x := by
      rcases h' with h₁ | h₂
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_sdiff.mp h₁).1
        have := hn w hw
        omega
      · exact hn _ (mem_sdiff.mp h₂).1
    lift x to ℕ using hx₀
    have e := constantBit h hs ht (boundary_bit hn hb h')
    rw [show (↑(s + 1) : ℤ) + ↑x = ↑(s + x + 1) by push_cast; omega,
      show (s : ℤ) + ↑x = ↑(s + x) by push_cast; omega, ← ha, ← ha, e]
  rw [show s + 2 = s + 1 + 1 by omega, overlap_step S T (s + 1), overlap_step S T s,
    stable _ (fun _ hx => Or.inl hx), stable _ (fun _ hx => Or.inr hx)]

/-- If the boundary check passes for a sweep, its intersection count is affine. -/
theorem overlap_affine {a b low width i : ℕ} {S T : Finset ℤ}
    (ha : ∀ x : ℕ, a.testBit x = true ↔ (x : ℤ) ∈ S)
    (hb : ∀ x : ℕ, b.testBit x = true ↔ (x : ℤ) ∈ T) (hn : ∀ x ∈ T, 0 ≤ x)
    (h : constantOverlapStep a b low width = true) (hi : i ≤ width) :
    (overlap S T (low + i) : ℤ) = overlap S T low +
      (i : ℤ) * ((overlap S T (low + 1) : ℤ) - overlap S T low) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i h₁ h₂ =>
    have e := diff_consecutive ha hb hn h (s := low + i) (by omega) (by omega)
    specialize h₁ (by omega)
    specialize h₂ (by omega)
    rw [show low + (i + 2) = low + i + 2 by omega]
    rw [show low + i + 1 = low + (i + 1) by omega, h₁, h₂] at e
    push_cast at e ⊢
    simp only [add_mul, one_mul] at e ⊢
    omega

end Fourfold.SmallBlock
