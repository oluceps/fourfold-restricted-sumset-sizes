module

public import Fourfold.Deficit
public import Fourfold.PairEncoding
public import Fourfold.PairCollisions
public import Fourfold.BalancedQuadruples
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pure fourth-order deficits from pairs of points

Equal four-sums from the paired rows correspond to balanced quadruples of indices.
Deleting the choice with both middle points marked leaves one representative of
each restricted four-sum, while the sums at lower orders are already injective.
-/

public section

namespace Fourfold

open Finset

private theorem card_rowUniverse (h : ℕ) : (rowUniverse h).card = 2*h := by
  rw [rowUniverse, card_product, card_range]
  have hbool : (univ : Finset Bool).card = 2 := by decide
  rw [hbool, Nat.mul_comm]

private theorem sums_rows (h j : ℕ) :
    sums j ((rowUniverse h).image (rowCode h)) =
      ((rowUniverse h).powersetCard j).image (fun U => ∑ p ∈ U, rowCode h p) := by
  ext x
  simp only [sums, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨U, ⟨hU, hcU⟩, rfl⟩
    let T := (rowUniverse h).filter (fun p => rowCode h p ∈ U)
    have hT : T ⊆ rowUniverse h := filter_subset _ _
    have himage : T.image (rowCode h) = U := by
      ext y
      simp only [T, mem_image, mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hp⟩, rfl⟩
        exact hp
      · intro hy
        obtain ⟨p, hp, rfl⟩ := mem_image.mp (hU hy)
        exact ⟨p, ⟨hp, hy⟩, rfl⟩
    have hinj : Set.InjOn (rowCode h) (↑T : Set (ℕ × Bool)) := (rowCode_injOn h).mono hT
    refine ⟨T, ⟨hT, ?_⟩, ?_⟩
    · rwa [← card_image_of_injOn hinj, himage]
    · rw [← himage]
      exact (sum_image (f := fun x : ℤ => x) hinj).symm
  · rintro ⟨T, ⟨hT, hcT⟩, rfl⟩
    have hinj : Set.InjOn (rowCode h) (↑T : Set (ℕ × Bool)) := (rowCode_injOn h).mono hT
    refine ⟨T.image (rowCode h), ⟨image_subset_image hT, ?_⟩, ?_⟩
    · rwa [card_image_of_injOn hinj]
    · exact sum_image hinj

private theorem marked_mem_powerset {h a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < h) :
    outerMarked a b c d ∈ (rowUniverse h).powersetCard 4 ∧
      innerMarked a b c d ∈ (rowUniverse h).powersetCard 4 := by
  have had := hab.trans (hbc.trans hcd)
  have hah := had.trans hd
  have hbh := (hbc.trans hcd).trans hd
  have hch := hcd.trans hd
  simp [outerMarked, innerMarked, mem_powersetCard, insert_subset_iff, singleton_subset_iff,
    hah, hbh, hch, hd, had.ne, hbc.ne]

private theorem outer_ne_inner {a b c d a' b' c' d' : ℕ} (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c') : outerMarked a b c d ≠ innerMarked a' b' c' d' := by
  intro he
  have ha : (a, true) ∈ innerMarked a' b' c' d' := he ▸ (mem_insert_self _ _)
  have ha' : (a', false) ∈ outerMarked a b c d := he.symm ▸ (mem_insert_self _ _)
  simp [innerMarked] at ha
  simp [outerMarked] at ha'
  omega

private def discardedChoices (h : ℕ) : Finset (Finset (ℕ × Bool)) :=
  (balancedQuadruples h).image fun (a,b,c,d) => innerMarked a b c d

private theorem card_discardedChoices (h : ℕ) :
    (discardedChoices h).card = (balancedQuadruples h).card := by
  unfold discardedChoices
  apply card_image_of_injOn
  rintro ⟨a,b,c,d⟩ hp ⟨a',b',c',d'⟩ hp' he
  have ⟨hab, hbc, hcd, _, _⟩ := mem_balancedQuadruples.mp hp
  have ⟨hab', hbc', hcd', _, _⟩ := mem_balancedQuadruples.mp hp'
  change innerMarked a b c d = innerMarked a' b' c' d' at he
  have ha : (a, false) ∈ innerMarked a' b' c' d' := he ▸ (mem_insert_self _ _)
  have hd : (d, false) ∈ innerMarked a' b' c' d' := he ▸ (by simp [innerMarked])
  have hb : (b, true) ∈ innerMarked a' b' c' d' := he ▸ (by simp [innerMarked])
  have hc : (c, true) ∈ innerMarked a' b' c' d' := he ▸ (by simp [innerMarked])
  simp [innerMarked] at ha hb hc hd
  simp only [Prod.mk.injEq]
  omega

private theorem discardedChoices_subset (h : ℕ) :
    discardedChoices h ⊆ (rowUniverse h).powersetCard 4 := by
  intro U hU
  obtain ⟨⟨a,b,c,d⟩, hp, rfl⟩ := mem_image.mp hU
  obtain ⟨hab, hbc, hcd, hd, _⟩ := mem_balancedQuadruples.mp hp
  exact (marked_mem_powerset hab hbc hcd hd).2

private theorem outer_not_discarded {h a b c d : ℕ} (hab : a < b) (hbc : b < c) :
    outerMarked a b c d ∉ discardedChoices h := by
  intro hU
  obtain ⟨⟨a',b',c',d'⟩, hp, he⟩ := mem_image.mp hU
  obtain ⟨hab', hbc', _, _, _⟩ := mem_balancedQuadruples.mp hp
  exact outer_ne_inner hab hbc hab' hbc' he.symm

private theorem inner_discarded {h a b c d : ℕ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hd : d < h) (he : a + d = b + c) :
    innerMarked a b c d ∈ discardedChoices h :=
  mem_image.mpr ⟨(a,b,c,d), mem_balancedQuadruples.mpr ⟨hab, hbc, hcd, hd, he⟩, rfl⟩

private theorem card_sums_rows_four (h : ℕ) :
    (sums 4 ((rowUniverse h).image (rowCode h))).card =
      (2*h).choose 4 - (balancedQuadruples h).card := by
  let full := (rowUniverse h).powersetCard 4
  let keep := full \ discardedChoices h
  let f := fun U : Finset (ℕ × Bool) => ∑ p ∈ U, rowCode h p
  have hsame : full.image f = keep.image f := by
    refine Subset.antisymm ?_ (image_subset_image sdiff_subset)
    intro x hx
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hx
    by_cases hu : U ∈ discardedChoices h
    · obtain ⟨⟨a,b,c,d⟩, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨hab, hbc, hcd, hd, he⟩ := mem_balancedQuadruples.mp hp
      obtain ⟨ho, hi⟩ := marked_mem_powerset hab hbc hcd hd
      have ho' := mem_powersetCard.mp ho
      have hi' := mem_powersetCard.mp hi
      refine mem_image.mpr ⟨outerMarked a b c d, mem_sdiff.mpr ⟨ho, outer_not_discarded hab hbc⟩, ?_⟩
      exact (sum_rowCode_eq_iff ho'.1 hi'.1 ho'.2.le hi'.2.le).mpr
        (pair_collision_converse hab hbc hcd he)
    · exact mem_image.mpr ⟨U, mem_sdiff.mpr ⟨hU, hu⟩, rfl⟩
  have hinj : Set.InjOn f keep := by
    intro U hU V hV he
    obtain ⟨hU, hnU⟩ := mem_sdiff.mp hU
    obtain ⟨hV, hnV⟩ := mem_sdiff.mp hV
    have hu := mem_powersetCard.mp hU
    have hv := mem_powersetCard.mp hV
    obtain ⟨hf, hm, hs⟩ := (sum_rowCode_eq_iff hu.1 hv.1 hu.2.le hv.2.le).mp he
    rcases pair_collision hu.2.le hf hm hs with hUV | ⟨a,b,c,d,hab,hbc,hcd,hbal,hcases⟩
    · exact hUV
    · rcases hcases with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · have hd : d < h := mem_rowUniverse.mp (hv.1 (by simp [innerMarked] : (d,false) ∈ _))
        exact (hnV (inner_discarded hab hbc hcd hd hbal)).elim
      · have hd : d < h := mem_rowUniverse.mp (hu.1 (by simp [innerMarked] : (d,false) ∈ _))
        exact (hnU (inner_discarded hab hbc hcd hd hbal)).elim
  rw [sums_rows]
  change (full.image f).card = _
  rw [hsame, card_image_of_injOn hinj, show keep = full \ discardedChoices h by rfl,
    card_sdiff_of_subset (discardedChoices_subset h), card_discardedChoices,
    card_powersetCard, card_rowUniverse]

/-- Paired rows have maximal lower counts and one four-sum collision per balanced quadruple. -/
theorem exists_pureFourDeficit_balancedQuadruples (h : ℕ) :
    ∃ G : Finset ℤ, G.card = 2*h ∧ PureFourDeficit G (balancedQuadruples h).card := by
  let G := (rowUniverse h).image (rowCode h)
  have hc : G.card = 2*h := (card_image_of_injOn (rowCode_injOn h)).trans (card_rowUniverse h)
  refine ⟨G, hc, ⟨?_, ?_⟩⟩
  · intro j hj
    have hinj : Set.InjOn (fun U => ∑ p ∈ U, rowCode h p) ((rowUniverse h).powersetCard j) := by
      intro U hu V hv he
      obtain ⟨hU, hcU⟩ := mem_powersetCard.mp hu
      obtain ⟨hV, hcV⟩ := mem_powersetCard.mp hv
      obtain ⟨hf, hm, hs⟩ := (sum_rowCode_eq_iff hU hV (by omega) (by omega)).mp he
      exact pair_collision_eq_of_card_le_three (by omega) hf hm hs
    dsimp only [G]
    rw [sums_rows, card_image_of_injOn hinj, card_powersetCard,
      card_image_of_injOn (rowCode_injOn h)]
  · have hb : (balancedQuadruples h).card ≤ (2*h).choose 4 := by
      have hb := card_le_card (discardedChoices_subset h)
      rwa [card_discardedChoices, card_powersetCard, card_rowUniverse] at hb
    dsimp only [G]
    rw [card_sums_rows_four, Nat.cast_sub hb, card_image_of_injOn (rowCode_injOn h), card_rowUniverse]

end Fourfold
