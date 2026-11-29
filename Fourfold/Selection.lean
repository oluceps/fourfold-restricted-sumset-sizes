module

public import Fourfold.Basic

public section

namespace Fourfold

open Finset

/-- The canonical witnesses have the original block and three negative points. -/
theorem child_structure {m p q r u : ℤ} (hm : 7 ≤ m) (hp : 0 < p)
    (hq : p < q) (hr : q < r) (hu : m ≤ u) :
    ((insert u (parent m p q r)).card : ℤ) = m + 4 ∧
    block m ⊆ insert u (parent m p q r) := by
  have h₁ : -p ∉ block m := by simp only [block, mem_Icc]; omega
  have h₂ : -q ∉ insert (-p) (block m) := by simp only [block, mem_insert, mem_Icc]; omega
  have h₃ : -r ∉ insert (-q) (insert (-p) (block m)) := by
    simp only [block, mem_insert, mem_Icc]; omega
  have h₄ : u ∉ parent m p q r := by simp only [parent, block, mem_insert, mem_Icc]; omega
  constructor
  · rw [card_insert_of_notMem h₄, parent, card_insert_of_notMem h₃, card_insert_of_notMem h₂,
      card_insert_of_notMem h₁, block, Int.card_Icc]
    omega
  · intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hx)))

/-- The interval inside every parent already has enough triples for adjacent runs to meet. -/
theorem parent_three_seven {m : ℤ} (hm : 7 ≤ m) (p q r : ℤ) :
    7 ≤ ((sums 3 (parent m p q r)).card : ℤ) := by
  have sub : sums 3 (block m) ⊆ sums 3 (parent m p q r) := by
    intro x hx
    obtain ⟨U, hU, hsum⟩ := mem_image.mp hx
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
    apply mem_image.mpr
    refine ⟨U, mem_powersetCard.mpr ⟨?_, hcard⟩, hsum⟩
    intro y hy
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (hsub hy)))
  have hh := card_le_card sub
  rw [block_three hm, Int.card_Icc] at hh
  omega

/-- Select a parent by rounding its first reachable size down in the appropriate stage. -/
theorem select_stage {m t : ℤ} (hlo : 4*m+1 ≤ t)
    {P : Prop}
    (one : ∀ p : ℤ, 1 ≤ p → p ≤ m-1 → 4*m+3*p-2 ≤ t → t ≤ 4*m+3*p+1 → P)
    (two : ∀ q : ℤ, m ≤ q → q ≤ 3*m-4 → 5*m+2*q-5 ≤ t → t ≤ 5*m+2*q-2 → P)
    (three : ∀ r : ℤ, 3*m-3 ≤ r → r ≤ 7*m-11 → 8*m+r-10 ≤ t → t ≤ 8*m+r-7 → P)
    (last : 15*m-21 ≤ t → P) : P := by
  by_cases h₁ : t < 7*m-5
  · exact one ((t-4*m+2)/3) (by omega) (by omega) (by omega) (by omega)
  by_cases h₂ : t < 11*m-13
  · exact two ((t-5*m+5)/2) (by omega) (by omega) (by omega) (by omega)
  by_cases h₃ : t < 15*m-21
  · exact three (t-8*m+10) (by omega) (by omega) (by omega) (by omega)
  exact last (by omega)

end Fourfold
