module

public import Fourfold.Padding
public import Fourfold.Weighted

/-!
# Starting spectra for at most three outliers

Moving the first point brings the weighted count within three of the target.
For two or three outliers, the second point creates the required overlap in
order four. Separated padding preserves that deficit.
-/

public section

namespace Fourfold

open Finset

private theorem block_card_int {m : ℤ} (hm : 0 ≤ m) : ((block m).card : ℤ) = m := by
  rw [block, Int.card_Icc]
  omega

private theorem notMem_block_of_le {m v : ℤ} (hv : m ≤ v) : v ∉ block m := by
  simp only [block, mem_Icc]
  omega

/-- The second point creates exactly `d` four-sum collisions, which survive `b` separated insertions. -/
private theorem padded_tuned_block (b : ℕ) {m v d : ℤ} (hm : 8 ≤ m) (hv : m ≤ v)
    (hd₀ : 0 ≤ d) (hd₃ : d ≤ 3) :
    ∃ A : Finset ℤ, block m ⊆ A ∧ (A.card : ℤ) = m + (b + 2 : ℕ) ∧
      ((sums 4 A).card : ℤ) = weight (b + 1) (insert v (block m)) - d := by
  let B := insert v (block m)
  let w := v + 3*m - 8 - d
  have hvfresh := notMem_block_of_le hv
  have hmw : v < w := by dsimp [w]; omega
  have hB : ∀ x ∈ B, 0 ≤ x ∧ x ≤ v := by
    intro x hx
    simp only [B, mem_insert, block, mem_Icc] at hx
    omega
  have hwfresh : w ∉ B := fun hw => (not_le_of_gt hmw) (hB w hw).2
  have hnonneg : ∀ x ∈ insert w B, 0 ≤ x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · exact (hB x hx).1
  have hm₄ : 4 ≤ m := by omega
  have h₂ : sums 2 B = Icc 1 (2*m - 3) ∪ Icc v (v + m - 1) := by
    dsimp only [B]
    rw [sums_insert (j := 1) hvfresh, sums_one, block_two_of_four hm₄,
      block, image_add_icc, add_zero, add_sub_assoc]
  have h₃ : sums 3 B = Icc 3 (3*m - 6) ∪ Icc (v + 1) (v + (2*m - 3)) := by
    dsimp only [B]
    rw [sums_insert (j := 2) hvfresh, block_three_of_four hm₄, block_two_of_four hm₄, image_add_icc]
  have h₄ : sums 4 B = Icc 6 (4*m - 10) ∪ Icc (v + 3) (v + (3*m - 6)) := by
    dsimp only [B]
    rw [sums_insert (j := 3) hvfresh, block_four_of_four hm₄, block_three_of_four hm₄, image_add_icc]
  have hdisj₂ : Disjoint (sums 2 B) ((sums 1 B).image (w + ·)) := by
    refine disjoint_left.mpr fun x hx hnew => ?_
    rw [sums_one] at hnew
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hnew
    have hy₀ := (hB y hy).1
    simp only [h₂, mem_union, mem_Icc, w] at hx
    omega
  have hdisj₃ : Disjoint (sums 3 B) ((sums 2 B).image (w + ·)) := by
    refine disjoint_left.mpr fun x hx hnew => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hnew
    simp only [h₃, h₂, mem_union, mem_Icc, w] at hx hy
    omega
  have hoverlap : sums 4 B ∩ (sums 3 B).image (w + ·) =
      Icc (v + 3*m - 5 - d) (v + 3*m - 6) := by
    ext x
    simp only [h₄, h₃, image_union, image_add_icc, mem_inter, mem_union, mem_Icc, w]
    omega
  have hintersection : (((sums 4 B) ∩ (sums 3 B).image (w + ·)).card : ℤ) = d := by
    rw [hoverlap, Int.card_Icc]
    omega
  have hcard₂ : (sums 2 (insert w B)).card = (sums 2 B).card + B.card := by
    rw [sums_insert (j := 1) hwfresh, card_union_of_disjoint hdisj₂,
      card_image_of_injective _ (add_right_injective w), sums_one]
  have hcard₃ : (sums 3 (insert w B)).card = (sums 3 B).card + (sums 2 B).card := by
    rw [sums_insert (j := 2) hwfresh, card_union_of_disjoint hdisj₃,
      card_image_of_injective _ (add_right_injective w)]
  have hcard₄ : ((sums 4 (insert w B)).card : ℤ) =
      ((sums 4 B).card : ℤ) + (sums 3 B).card - d := by
    have hcount := card_union_add_card_inter (sums 4 B) ((sums 3 B).image (w + ·))
    rw [← sums_insert (j := 3) hwfresh, card_image_of_injective _ (add_right_injective w)] at hcount
    simp only [Nat.reduceAdd] at hcount
    omega
  obtain ⟨A, hsub, hcard, hsum⟩ := exists_padded (insert w B) hnonneg b
  refine ⟨A, (subset_insert v _).trans ((subset_insert w B).trans hsub), ?_, ?_⟩
  · rw [card_insert_of_notMem hwfresh] at hcard
    dsimp only [B] at hcard
    rw [card_insert_of_notMem hvfresh] at hcard
    have hc := block_card_int (m := m) (by omega)
    omega
  · rw [hsum, hcard₄, hcard₃, hcard₂, card_insert_of_notMem hwfresh]
    change _ = weight (b + 1) B - d
    simp only [weight, Nat.choose_succ_succ, Nat.reduceSucc, Nat.choose_one_right, Nat.cast_add,
      Nat.cast_one, mul_add, add_mul, one_mul, mul_one]
    omega

/-- Every target between the consecutive-set minimum and the weighted cap is realized
for at most three outliers and a block of length at least eight. -/
theorem block_spectrum_few_outliers (m r t : ℕ) (hm : 8 ≤ m) (hr : r ≤ 3)
    (hlo : 4*(m + r) - 15 ≤ t) (hhi : (t : ℤ) ≤ weight r (block m)) :
    ∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums 4 A).card = t := by
  induction r generalizing m with
  | zero =>
    have hc := block_card_int (m := (m : ℤ)) (by omega)
    have hs : ((sums 4 (block (m : ℤ))).card : ℤ) = 4 * (m : ℤ) - 15 := by
      rw [block_four (by omega), Int.card_Icc]
      omega
    have ht : (t : ℤ) ≤ (sums 4 (block (m : ℤ))).card := by simpa [weight] using hhi
    exact ⟨block m, by omega, Subset.rfl, by omega⟩
  | succ q ih =>
    by_cases hprev : (t : ℤ) ≤ weight q (block ((m + 1 : ℕ) : ℤ))
    · obtain ⟨A, hcard, hblock, hsum⟩ := ih (m := m + 1) (by omega) (by omega) (by omega) hprev
      exact ⟨A, by omega, (Icc_subset_Icc_right (by omega)).trans hblock, hsum⟩
    · have hm₇ : (7 : ℤ) ≤ m := by omega
      have hloCap : cap q ((m : ℤ) + 1) ≤ t := by
        rw [Nat.cast_add, Nat.cast_one, weight_block q (by omega)] at hprev
        exact le_of_not_ge hprev
      rw [weight_block (q + 1) hm₇] at hhi
      obtain ⟨v, d, hv, _, hd₀, hdstep, htarget⟩ := weight_block_bridge hm₇ hloCap hhi
      cases q with
      | zero =>
        have hdle : d ≤ 0 := by simpa [weightStep] using hdstep
        have hs : ((sums 4 (insert v (block (m : ℤ)))).card : ℤ) - d = t := by
          simpa [weight] using htarget
        refine ⟨insert v (block m), ?_, subset_insert _ _, by omega⟩
        rw [card_insert_of_notMem (notMem_block_of_le hv)]
        have hc := block_card_int (m := (m : ℤ)) (by omega)
        omega
      | succ b =>
        have hchoose : (b + 1).choose 2 ≤ 1 :=
          (Nat.choose_le_choose 2 (show b + 1 ≤ 2 by omega)).trans_eq (by decide)
        have hd₃ : d ≤ 3 := by
          unfold weightStep at hdstep
          omega
        obtain ⟨A, hblock, hcard, hsum⟩ := padded_tuned_block b (by omega) hv hd₀ hd₃
        exact ⟨A, by omega, hblock, by omega⟩

end Fourfold
