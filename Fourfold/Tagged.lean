module

public import Fourfold.Gradient
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Three tags with a prescribed overlap

The quotient of a four-sum by the first tag identifies which large points were used,
except at quotient four. There the pair of smaller tags and the largest tag contribute
respectively the pair sums and the shifted triple sums of the original set.
-/

@[expose] public section

namespace Fourfold

open Finset

/-- Adjoin `x`, `y`, and `x + y + s`, with `x = 100 * (M + 1)` and `y = 3 * x`. -/
def tagged (B : Finset ℤ) (M s : ℤ) : Finset ℤ :=
  let x := 100 * (M + 1)
  let y := 3 * x
  insert (x + y + s) (insert y (insert x B))

theorem subset_tagged (B : Finset ℤ) (M s : ℤ) : B ⊆ tagged B M s :=
  (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))

/-- Each tag is fresh when inserted after its predecessors. -/
theorem tags_fresh {B : Finset ℤ} {M s x : ℤ} (hx : x = 100 * (M + 1))
    (hM : 1 ≤ M) (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (hs : 0 ≤ s) :
    x ∉ B ∧ 3*x ∉ insert x B ∧ x + 3*x + s ∉ insert (3*x) (insert x B) := by
  have outside (t : ℤ) (ht : M < t) : t ∉ B := fun h => (not_lt_of_ge (hB t h).2) ht
  simp only [mem_insert, not_or]
  exact ⟨outside _ (by omega), ⟨by omega, outside _ (by omega)⟩,
    by omega, by omega, outside _ (by omega)⟩

/-- The three tags are distinct and lie above the original set. -/
theorem tagged_card {B : Finset ℤ} {M s : ℤ} (hM : 1 ≤ M)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (hs : 0 ≤ s) :
    (tagged B M s).card = B.card + 3 := by
  obtain ⟨hx, hy, hz⟩ := tags_fresh rfl hM hB hs
  simp only [tagged, card_insert_of_notMem hz, card_insert_of_notMem hy, card_insert_of_notMem hx]

private theorem sum_bounds {B : Finset ℤ} {M t : ℤ} {j : ℕ}
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (ht : t ∈ sums j B) : 0 ≤ t ∧ t ≤ (j : ℤ) * M := by
  obtain ⟨U, hU, rfl⟩ := mem_image.mp ht
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hU
  refine ⟨sum_nonneg (fun b hb => (hB b (hsub hb)).1), ?_⟩
  calc ∑ b ∈ U, b ≤ ∑ _b ∈ U, M := sum_le_sum fun b hb => (hB b (hsub hb)).2
       _ = (j : ℤ) * M := by rw [sum_const, hc, nsmul_eq_mul]

/-- Translates at different multiples of `x` are disjoint if every remainder lies in `[0,x)`. -/
private theorem card_layers (indices : Finset ℤ) (row : ℤ → Finset ℤ) {x : ℤ} (hx : 0 < x)
    (hr : ∀ i ∈ indices, ∀ r ∈ row i, 0 ≤ r ∧ r < x) :
    (indices.biUnion (fun i => (row i).image (x * i + ·))).card = ∑ i ∈ indices, (row i).card := by
  have quotient {i r : ℤ} (hi : i ∈ indices) (h : r ∈ row i) : (x*i + r) / x = i := by
    obtain ⟨lo, hi'⟩ := hr i hi r h
    rw [Int.mul_add_ediv_left _ _ (ne_of_gt hx), Int.ediv_eq_zero_of_lt lo hi', add_zero]
  rw [card_biUnion]
  · simp only [card_image_of_injective _ (add_right_injective _)]
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    obtain ⟨r', hr', he⟩ := mem_image.mp ht'
    exact hij ((quotient hi hr).symm.trans (he ▸ quotient hj hr'))

private def indices : Finset ℤ := {0, 1, 3, 4, 5, 7, 8}

/-- Remainders, indexed by the coefficient of the first tag. -/
private def row (B : Finset ℤ) (s : ℤ) : ℤ → Finset ℤ
  | 0 => sums 4 B
  | 1 | 3 => sums 3 B
  | 4 => sums 2 B ∪ (sums 3 B).image (s + ·)
  | 5 | 7 => (sums 2 B).image (s + ·)
  | 8 => B.image (s + ·)
  | _ => ∅

private theorem tagged_layers {B : Finset ℤ} {M s : ℤ} (hM : 1 ≤ M)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (hs : 0 ≤ s) :
    let x := 100 * (M + 1)
    sums 4 (tagged B M s) = indices.biUnion (fun i => (row B s i).image (x*i + ·)) := by
  let x := 100 * (M + 1)
  obtain ⟨hx, hy, hz⟩ := tags_fresh (x := x) rfl hM hB hs
  change sums 4 (insert (x + 3*x + s) (insert (3*x) (insert x B))) =
    indices.biUnion (fun i => (row B s i).image (x*i + ·))
  simp only [sums_insert (j := 3) hz, sums_insert (j := 3) hy, sums_insert (j := 2) hy,
    sums_insert (j := 3) hx, sums_insert (j := 2) hx, sums_insert (j := 1) hx, sums_one,
    indices, biUnion_insert, singleton_biUnion, row, image_union, image_image]
  simp only [Function.comp_def, mul_zero, zero_add, image_id', mul_one]
  simp only [Nat.reduceAdd, show x*3 = 3*x by omega, show x*4 = x + 3*x by omega,
    show x*5 = x + 3*x + x by omega, show x*7 = x + 3*x + 3*x by omega,
    show x*8 = x + 3*x + 3*x + x by omega]
  ac_rfl

/-- Four-sum cardinality after adjoining the three tags, including the collision at `4*x`. -/
theorem tagged_four_card {B : Finset ℤ} {M s : ℤ} (hM : 1 ≤ M)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (hs : 0 ≤ s) (hsM : s ≤ 8 * M) :
    ((sums 4 (tagged B M s)).card : ℤ) =
      ((sums 4 B).card : ℤ) + 3 * ((sums 3 B).card : ℤ) + 3 * ((sums 2 B).card : ℤ) + B.card -
        ((sums 2 B) ∩ (sums 3 B).image (s + ·)).card := by
  let x := 100 * (M + 1)
  have hr (i : ℤ) (hi : i ∈ indices) (r : ℤ) (h : r ∈ row B s i) : 0 ≤ r ∧ r < x := by
    simp only [indices, mem_insert, mem_singleton] at hi
    have small {j : ℕ} {v : ℤ} (hv : v ∈ sums j B) (hj : j ≤ 4) : 0 ≤ v ∧ v ≤ 4*M :=
      ⟨(sum_bounds hB hv).1, (sum_bounds hB hv).2.trans
        (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hj) (by omega))⟩
    have plain {j : ℕ} (hv : r ∈ sums j B) (hj : j ≤ 4) : 0 ≤ r ∧ r < x := by
      have := small hv hj
      dsimp [x]
      omega
    have shifted {j : ℕ} (hr : r ∈ (sums j B).image (s + ·)) (hj : j ≤ 4) : 0 ≤ r ∧ r < x := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hr
      have := small hv hj
      dsimp [x]
      omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [row, mem_union] at h
    · exact plain h (by decide)
    · exact plain h (by decide)
    · exact plain h (by decide)
    · exact h.elim (fun h => plain h (by decide)) (fun h => shifted h (by decide))
    · exact shifted h (by decide)
    · exact shifted h (by decide)
    · rw [← sums_one B] at h
      exact shifted h (by decide)
  rw [tagged_layers hM hB hs, card_layers indices (row B s) (x := x) (by dsimp [x]; omega) hr]
  have collision := card_union_add_card_inter (sums 2 B) ((sums 3 B).image (s + ·))
  simp only [card_image_of_injective _ (add_right_injective _)] at collision
  simp [indices, row, card_image_of_injective _ (add_right_injective _)]
  omega

/-- A three-point extension of `B` realizing the weighted total minus the prescribed overlap. -/
theorem exists_tagged_extension {B : Finset ℤ} {M s : ℤ} (hM : 1 ≤ M)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M) (hs : 0 ≤ s) (hsM : s ≤ 8 * M) :
    ∃ A : Finset ℤ, B ⊆ A ∧ A.card = B.card + 3 ∧ ((sums 4 A).card : ℤ) =
      taggedTotal B - ((sums 2 B) ∩ (sums 3 B).image (s + ·)).card :=
  ⟨tagged B M s, subset_tagged B M s, tagged_card hM hB hs, tagged_four_card hM hB hs hsM⟩

end Fourfold
