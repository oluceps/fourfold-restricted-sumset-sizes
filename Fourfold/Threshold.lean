module

public import Fourfold.Bounds
public import Fourfold.Cap
public import Fourfold.Deficit

/-!
# Threshold transfer for restricted four-sum spectra

`block_spectrum_total` uses `SmallBlockSpectra` through 17 outliers and pure four-deficit
gadgets from 17 tags onwards. Its upper endpoint `weight r (block m)` uses the actual
restricted-sum cardinalities, including those of blocks of length one, two, and three.
-/

public section

namespace Fourfold

open Finset

private theorem block_subset_succ (m : ℕ) : block (m : ℤ) ⊆ block ((m + 1 : ℕ) : ℤ) :=
  Icc_subset_Icc_right (by omega)

private theorem weightStep_sub_one (q : ℕ) : weightStep q - 1 = ((q + 1).choose 2 : ℤ) := by
  have hpas : (q + 1).choose 2 = q + q.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [hpas, Nat.cast_add, weightStep]
  omega

/-- Existence through the physical cap for at most 17 outliers and at least four points. -/
@[expose] def SmallBlockSpectra : Prop :=
  ∀ (m r t : ℕ), 1 ≤ m → r ≤ 17 → 4 ≤ m + r →
    4*(m + r) - 15 ≤ t → (t : ℤ) ≤ weight r (block m) →
    ∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums 4 A).card = t

/-- A pure order-four deficit gadget for each required tag count and deficit. -/
@[expose] def PureFourDeficitThreshold : Prop :=
  ∀ (q : ℕ), 17 ≤ q → ∀ (d : ℤ), 0 ≤ d → d ≤ ((q + 1).choose 2 : ℤ) →
    ∃ G : Finset ℤ, G.card = q ∧ PureFourDeficit G d

/-- If only the pair row falls short, each missing pair costs `q.choose 2` four-sums. -/
private theorem weight_add_pair_deficit (q n e : ℕ) (B : Finset ℤ) (hn : n ≤ 4)
    (h : B.card = n ∧ (sums 2 B).card + e = n.choose 2 ∧
      (sums 3 B).card = n.choose 3 ∧ (sums 4 B).card = n.choose 4) :
    weight q B + (q.choose 2 : ℤ) * e = ((q + n).choose 4 : ℤ) := by
  obtain ⟨hc, h₂, h₃, h₄⟩ := h
  rw [weight, hc, h₃, h₄]
  have pairs : ((sums 2 B).card : ℤ) + e = n.choose 2 := by exact_mod_cast h₂
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.choose_succ_succ, Nat.choose_zero_succ, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.add_zero] at pairs ⊢ <;> grind

private theorem short_block_weight (q m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) :
    weight q (block m) = ((q + m).choose 4 : ℤ) := by
  suffices weight q (block m) + (q.choose 2 : ℤ) * 0 = ((q + m).choose 4 : ℤ) by simpa using this
  apply weight_add_pair_deficit q m 0 (block m) (by omega)
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl <;> decide

/-- Between successive physical caps, one extra point and a pure deficit suffice. -/
private theorem physical_cap_bridge {q m : ℕ} {t : ℤ} (hm : 1 ≤ m)
    (hl : weight q (block (m + 1 : ℕ)) < t) (hu : t ≤ weight (q + 1) (block m)) :
    ∃ v d : ℤ, m ≤ v ∧ 0 ≤ d ∧ d ≤ ((q + 1).choose 2 : ℤ) ∧
      weight q (insert v (block m)) - d = t := by
  by_cases hlong : 4 ≤ m
  · rw [weight_block_of_four q (by omega)] at hl
    rw [weight_block_of_four (q + 1) (by omega)] at hu
    obtain ⟨v, d, hv, _, hd, hstep, ht⟩ := weight_block_bridge_of_four (by omega)
      (by exact_mod_cast hl.le) hu
    exact ⟨v, d, hv, hd, hstep.trans_eq (weightStep_sub_one q), ht⟩
  rw [short_block_weight _ _ hm (by omega)] at hu
  by_cases hthree : m = 3
  · subst m
    have hfull : weight q (insert 4 (block 3)) = ((q + 4).choose 4 : ℤ) := by
      simpa using weight_add_pair_deficit q 4 0 (insert 4 (block 3)) le_rfl (by decide)
    have hprev : weight q (block 4) + q.choose 2 = ((q + 4).choose 4 : ℤ) := by
      simpa using weight_add_pair_deficit q 4 1 (block 4) le_rfl (by decide)
    change weight q (block 4) < t at hl
    change t ≤ ((q + 4).choose 4 : ℤ) at hu
    have hstep : q.choose 2 ≤ (q + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ q)
    refine ⟨4, ((q + 4).choose 4 : ℤ) - t, by decide, by omega, by omega, ?_⟩
    change weight q (insert 4 (block 3)) - _ = t
    omega
  · rw [short_block_weight q (m + 1) (by omega) (by omega)] at hl
    rw [show q + 1 + m = q + (m + 1) by omega] at hu
    omega

/-- Conditional exact four-spectrum for every nonempty prescribed block and total size at least four. -/
theorem block_spectrum_total (hsmall : SmallBlockSpectra) (hpure : PureFourDeficitThreshold)
    (m r t : ℕ) (hm : 1 ≤ m) (hk : 4 ≤ m + r) :
    (∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m + r) - 15 ≤ t ∧ (t : ℤ) ≤ weight r (block m) := by
  constructor
  · rintro ⟨A, hc, hb, rfl⟩
    exact ⟨hc ▸ sums_four_lower_bound A (by omega), weight_bound_of_block (by omega) (by omega) hb⟩
  · rintro ⟨hl, hu⟩
    induction r generalizing m with
    | zero => exact hsmall m 0 t hm (by decide) hk hl hu
    | succ q ih =>
      by_cases hq : 17 ≤ q
      · by_cases hprev : (t : ℤ) ≤ weight q (block (m + 1 : ℕ))
        · obtain ⟨A, hc, hb, ht⟩ := ih (m := m + 1) (by omega) (by omega) (by omega) hprev
          exact ⟨A, by omega, (block_subset_succ m).trans hb, ht⟩
        · obtain ⟨v, d, hv, hd, hd', ht⟩ := physical_cap_bridge hm (lt_of_not_ge hprev) hu
          obtain ⟨G, hG, hdef⟩ := hpure q hq d hd hd'
          obtain ⟨M, N, _, hB, hc, hs⟩ := exists_separatedUnion_four_deficit (insert v (block m)) 0 hdef
          have hv' : v ∉ block m := by simp only [block, mem_Icc]; omega
          have hblock : (block m).card = m := by rw [block, Int.card_Icc]; omega
          rw [card_insert_of_notMem hv', hblock, hG] at hc
          rw [hG] at hs
          exact ⟨_, by omega, (subset_insert _ _).trans hB, by omega⟩
      · exact hsmall m (q + 1) t hm (by omega) hk hl hu

/-- Translation gives the same spectrum for a block starting at any integer. -/
theorem consecutive_spectrum_total (hsmall : SmallBlockSpectra) (hpure : PureFourDeficitThreshold)
    (m r t : ℕ) (a : ℤ) (hm : 1 ≤ m) (hk : 4 ≤ m + r) :
    (∃ A : Finset ℤ, A.card = m + r ∧ Icc a (a + (m : ℤ) - 1) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m + r) - 15 ≤ t ∧ (t : ℤ) ≤ weight r (block m) := by
  rw [← block_spectrum_total hsmall hpure m r t hm hk]
  constructor
  · rintro ⟨A, hA, hb, hs⟩
    refine ⟨A.image (-a + ·), ?_, ?_, ?_⟩
    · rwa [card_image_of_injective _ (add_right_injective _)]
    · intro x hx
      refine mem_image.mpr ⟨a + x, hb ?_, by omega⟩
      simp only [block, mem_Icc] at hx ⊢
      omega
    · rwa [sums_image_add_left, card_image_of_injective _ (add_right_injective _)]
  · rintro ⟨A, hA, hb, hs⟩
    refine ⟨A.image (a + ·), ?_, ?_, ?_⟩
    · rwa [card_image_of_injective _ (add_right_injective _)]
    · intro x hx
      refine mem_image.mpr ⟨x - a, hb ?_, by omega⟩
      simp only [block, mem_Icc] at hx ⊢
      omega
    · rwa [sums_image_add_left, card_image_of_injective _ (add_right_injective _)]

/-- The unrestricted interval is realized even with the block `0, 1, 2` prescribed. -/
theorem fourfold_spectrum_total (hsmall : SmallBlockSpectra) (hpure : PureFourDeficitThreshold)
    (k t : ℕ) (hk : 4 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ block 3 ⊆ A ∧ (sums 4 A).card = t) ↔
      4*k - 15 ≤ t ∧ t ≤ k.choose 4 := by
  have h := block_spectrum_total hsmall hpure 3 (k - 3) t (by decide) (by omega)
  rw [short_block_weight _ 3 (by decide) (by decide)] at h
  have hsize : k - 3 + 3 = k := by omega
  rw [hsize, Nat.add_comm 3, hsize] at h
  simpa only [Int.ofNat_le, Nat.cast_ofNat] using h

end Fourfold
