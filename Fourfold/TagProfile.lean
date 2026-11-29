module

public import Fourfold.Tagged

/-!
# Restricted sums of the tuned tagged block

The prescribed shift removes `d` four-sums. At degrees two and three each new tag
places the sums using it strictly above all sums of the same degree without it.
-/

public section

namespace Fourfold

open Finset

/-- The explicit shift makes the top `d` pair sums precisely the collision interval. -/
theorem tagged_block_overlap {m v d : ℤ} (hm : 7 ≤ m) (hv : m ≤ v)
    (hdhi : d ≤ m - 3) :
    let B := insert v (block m)
    let s := v + m - 3 - d
    ((sums 2 B) ∩ (sums 3 B).image (s + ·)) = Icc (v + m - d) (v + m - 1) := by
  have hvfresh : v ∉ block m := by simp only [block, mem_Icc]; omega
  dsimp only
  rw [sums_insert (j := 1) hvfresh, sums_insert (j := 2) hvfresh, sums_one,
    block_two hm, block_three hm]
  ext w
  simp only [block, image_union, image_add_icc, mem_inter, mem_union, mem_Icc]
  omega

/-- A separated insertion gives both the exact count and bounds for the next insertion. -/
private theorem separated_sums_insert {j : ℕ} {A : Finset ℤ} {t a b c e : ℤ}
    (ht : t ∉ A) (hOld : sums (j + 1) A ⊆ Icc a b) (hPrev : sums j A ⊆ Icc c e)
    (hgap : b < t + c) (hab : a ≤ b := by omega) (hce : c ≤ e := by omega) :
    (sums (j + 1) (insert t A)).card = (sums (j + 1) A).card + (sums j A).card ∧
      sums (j + 1) (insert t A) ⊆ Icc a (t + e) := by
  have hNew : (sums j A).image (t + ·) ⊆ Icc (t + c) (t + e) := by
    rw [← image_add_icc]
    exact image_subset_image hPrev
  rw [sums_insert ht]
  constructor
  · rw [card_union_of_disjoint, card_image_of_injective _ (add_right_injective t)]
    exact disjoint_left.mpr fun w hw hw' => by
      have := (mem_Icc.mp (hOld hw)).2
      have := (mem_Icc.mp (hNew hw')).1
      omega
  · intro w hw
    rcases mem_union.mp hw with hw | hw
    · have := mem_Icc.mp (hOld hw)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have := mem_Icc.mp (hNew hw)
      exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- Exact integer cardinalities in degrees four through one for the explicit tagged set. -/
theorem tagged_block_profile {m v d : ℤ} (hm : 7 ≤ m) (hv : m ≤ v) (hvhi : v ≤ 4*m - 9)
    (hd0 : 0 ≤ d) (hdhi : d ≤ m - 3) :
    let B := insert v (block m)
    let A := tagged B (4*m) (v + m - 3 - d)
    ((sums 4 A).card : ℤ) = taggedTotal B - d ∧
      ((sums 3 A).card : ℤ) = (sums 3 B).card + 3 * ((sums 2 B).card : ℤ) + 3 * B.card + 1 ∧
      ((sums 2 A).card : ℤ) = (sums 2 B).card + 3 * (B.card : ℤ) + 3 ∧
      (A.card : ℤ) = B.card + (3 : ℤ) ∧ (∀ a ∈ A, 0 ≤ a) := by
  let B := insert v (block m)
  let s := v + m - 3 - d
  let x := 100 * (4*m + 1)
  let y := 3*x
  let z := x + y + s
  have hB : B ⊆ Icc 0 v := by
    intro w hw
    simp only [B, block, mem_insert, mem_Icc] at hw
    exact mem_Icc.mpr (by omega)
  have hM : ∀ b ∈ B, 0 ≤ b ∧ b ≤ 4*m := fun b hb => by
    have := mem_Icc.mp (hB hb)
    omega
  have hs : v ≤ s := by dsimp [s]; omega
  have hs0 : 0 ≤ s := by omega
  have h4m : 1 ≤ 4*m := by omega
  obtain ⟨hx, hy, hz⟩ := tags_fresh (B := B) (x := x) rfl h4m hM hs0
  change y ∉ insert x B at hy
  change z ∉ insert y (insert x B) at hz
  have hxlarge : 3*v < x := by dsimp [x]; omega
  have hyval : y = 3*x := rfl
  have hzval : z = x + y + s := rfl
  have hB₁ : sums 1 B ⊆ Icc 0 v := by rwa [sums_one]
  have hvfresh : v ∉ block m := by simp only [block, mem_Icc]; omega
  have hB₂ : sums 2 B ⊆ Icc 1 (2*v) := by
    intro w hw
    dsimp only [B] at hw
    rw [sums_insert (j := 1) hvfresh, sums_one, block_two hm] at hw
    simp only [block, image_add_icc, mem_union, mem_Icc] at hw
    exact mem_Icc.mpr (by omega)
  have hB₃ : sums 3 B ⊆ Icc 0 (3*v) := by
    intro w hw
    simp only [B, sums_insert (j := 2) hvfresh, block_two hm, block_three hm,
      image_add_icc, mem_union, mem_Icc] at hw
    exact mem_Icc.mpr (by omega)
  have hx₁ : sums 1 (insert x B) ⊆ Icc 0 x := by
    rw [sums_one]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have := mem_Icc.mp (hB hw)
      exact mem_Icc.mpr (by omega)
  have hy₁ : sums 1 (insert y (insert x B)) ⊆ Icc 0 y := by
    rw [sums_one] at hx₁ ⊢
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have := mem_Icc.mp (hx₁ hw)
      exact mem_Icc.mpr (by omega)
  obtain ⟨cx₂, hx₂⟩ := separated_sums_insert hx hB₂ hB₁ (by omega)
  obtain ⟨cx₃, hx₃⟩ := separated_sums_insert hx hB₃ hB₂ (by omega)
  obtain ⟨cy₂, hy₂⟩ := separated_sums_insert hy hx₂ hx₁ (by omega)
  obtain ⟨cy₃, hy₃⟩ := separated_sums_insert hy hx₃ hx₂ (by omega)
  -- Before inserting z the top pair is at most x+y, and the top triple at most x+y+v.
  have cz₂ := (separated_sums_insert hz hy₂ hy₁ (by omega)).1
  have cz₃ := (separated_sums_insert hz hy₃ hy₂ (by omega)).1
  simp only [Nat.reduceAdd, sums_one, card_insert_of_notMem hx,
    card_insert_of_notMem hy] at cx₂ cx₃ cy₂ cy₃ cz₂ cz₃
  have hover := tagged_block_overlap hm hv hdhi
  have hcount : (((sums 2 B) ∩ (sums 3 B).image (s + ·)).card : ℤ) = d := by
    rw [hover, Int.card_Icc]
    omega
  have hfour := tagged_four_card h4m hM hs0 (show s ≤ 8*(4*m) by dsimp [s]; omega)
  have hcard := tagged_card h4m hM hs0
  refine ⟨by simpa only [taggedTotal, hcount] using hfour, ?_, ?_, by exact_mod_cast hcard, ?_⟩
  · change ((sums 3 (insert z (insert y (insert x B)))).card : ℤ) =
      (sums 3 B).card + 3 * ((sums 2 B).card : ℤ) + 3 * B.card + 1
    omega
  · change ((sums 2 (insert z (insert y (insert x B)))).card : ℤ) =
      (sums 2 B).card + 3 * (B.card : ℤ) + 3
    omega
  · intro a ha
    change a ∈ insert z (insert y (insert x B)) at ha
    simp only [mem_insert] at ha
    rcases ha with rfl | rfl | rfl | ha <;> first | omega | exact (hM a ha).1

/-- A nonnegative three-point extension with the prescribed four-sum count and full lower counts. -/
theorem exists_tagged_block_profile {m v d : ℤ} (hm : 7 ≤ m) (hv : m ≤ v)
    (hvhi : v ≤ 4*m - 9) (hd0 : 0 ≤ d) (hdhi : d ≤ m - 3) :
    let B := insert v (block m)
    ∃ A : Finset ℤ, B ⊆ A ∧ A.card = B.card + 3 ∧ (∀ a ∈ A, 0 ≤ a) ∧
      ((sums 4 A).card : ℤ) = taggedTotal B - d ∧
      ((sums 3 A).card : ℤ) = (sums 3 B).card + 3 * ((sums 2 B).card : ℤ) + 3 * B.card + 1 ∧
      ((sums 2 A).card : ℤ) = (sums 2 B).card + 3 * (B.card : ℤ) + 3 := by
  obtain ⟨hfour, hthree, htwo, hcard, hpos⟩ := tagged_block_profile hm hv hvhi hd0 hdhi
  exact ⟨_, subset_tagged _ _ _, by exact_mod_cast hcard, hpos, hfour, hthree, htwo⟩

end Fourfold
