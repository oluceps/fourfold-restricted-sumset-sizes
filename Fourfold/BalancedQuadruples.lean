module

public import Fourfold.Basic
import Mathlib.Data.Finset.Prod

/-!
# Balanced quadruples of row indices

The pairs of indices `{a,d}` and `{b,c}` have equal sums when `a+d=b+c`.
These quadruples count the collisions in the two-point rows used for pure deficits.
-/

public section

namespace Fourfold

open Finset

/-- Increasing quadruples in `[0,h)` with equal outer and inner pair sums. -/
def balancedQuadruples (h : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  ((range h) ×ˢ (range h) ×ˢ (range h) ×ˢ (range h)).filter
    fun (a, b, c, d) => a < b ∧ b < c ∧ c < d ∧ a + d = b + c

@[simp] theorem mem_balancedQuadruples {h a b c d : ℕ} :
    (a,b,c,d) ∈ balancedQuadruples h ↔ a < b ∧ b < c ∧ c < d ∧ d < h ∧ a+d = b+c := by
  simp only [balancedQuadruples, mem_filter, mem_product, mem_range]
  omega

theorem balancedQuadruples_mono : Monotone balancedQuadruples := by
  intro h k hk p hp
  obtain ⟨a,b,c,d⟩ := p
  simp only [mem_balancedQuadruples] at hp ⊢
  omega

/-- The new quadruples ending at `h` inject into pairs of earlier indices. -/
theorem card_balancedQuadruples_step (h : ℕ) :
    (balancedQuadruples (h+1)).card ≤ (balancedQuadruples h).card + h.choose 2 := by
  let new := balancedQuadruples (h+1) \ balancedQuadruples h
  have hcard := card_sdiff_add_card_eq_card (balancedQuadruples_mono (Nat.le_succ h))
  change new.card + (balancedQuadruples h).card = (balancedQuadruples (h+1)).card at hcard
  have hnew {a b c d : ℕ} (hp : (a,b,c,d) ∈ new) : a < b ∧ b < c ∧ c < h ∧ d = h ∧ a+d = b+c := by
    simp only [new, mem_sdiff, mem_balancedQuadruples] at hp
    omega
  have hcount : new.card ≤ ((range h).powersetCard 2).card := by
    apply card_le_card_of_injOn (fun p => {p.2.1, p.2.2.1})
    · rintro ⟨a,b,c,d⟩ hp
      obtain ⟨_, hbc, hch, _, _⟩ := hnew hp
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · simp only [insert_subset_iff, singleton_subset_iff, mem_range]
        omega
      · simp [ne_of_lt hbc]
    · rintro ⟨a,b,c,d⟩ hp ⟨a',b',c',d'⟩ hp' he
      obtain ⟨_, hbc, _, hd, hab⟩ := hnew hp
      obtain ⟨_, hbc', _, hd', hab'⟩ := hnew hp'
      change ({b,c} : Finset ℕ) = {b',c'} at he
      have hb' : b ∈ ({b',c'} : Finset ℕ) := he ▸ mem_insert_self _ _
      have hc' : c ∈ ({b',c'} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hb' hc'
      have hb : b = b' := by omega
      have hc : c = c' := by omega
      have ha : a = a' := by omega
      simp [ha, hb, hc, hd, hd']
  rw [card_powersetCard, card_range] at hcount
  omega

/-- Choose the starting index, the common outer gap, and the positive middle gap. -/
theorem cube_le_card_balancedQuadruples (n : ℕ) :
    n^3 ≤ (balancedQuadruples (4*n)).card := by
  let grid := (range n) ×ˢ (range n) ×ˢ (range n)
  have hgrid : grid.card = n^3 := by simp [grid, pow_succ, Nat.mul_assoc]
  rw [← hgrid]
  apply card_le_card_of_injOn (fun (a,j,l) => (a,a+j+1,a+j+l+2,a+2*j+l+3))
  · rintro ⟨a,j,l⟩ hp
    change (a,j,l) ∈ grid at hp
    change (a,a+j+1,a+j+l+2,a+2*j+l+3) ∈ balancedQuadruples (4*n)
    simp only [grid, mem_product, mem_range, mem_balancedQuadruples] at hp ⊢
    omega
  · rintro ⟨a,j,l⟩ _ ⟨a',j',l'⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega

end Fourfold
