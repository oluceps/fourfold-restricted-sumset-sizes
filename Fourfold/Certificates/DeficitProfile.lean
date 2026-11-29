module

public import Fourfold.Certificates.DeficitCoverage
public import Fourfold.Certificates.DeficitPopcount

/-!
# Checking pure four-deficit rows

The row's point list gives the integer finset. Distinctness gives its point
cost, and the restricted sum masks give the counts in orders two through four.
-/

@[expose] public section

namespace Fourfold.DeficitCertificate

/-- A row from `data/fourth_deficits.txt`. -/
structure Gadget where
  deficit : ℕ
  points : List ℕ

/-- The pair used by the coverage recurrence. -/
def Gadget.costDeficit (row : Gadget) : ℕ × ℕ := (row.points.length, row.deficit)

/-- Check distinct points, maximal pair and triple counts, and the exact fourth deficit. -/
def Gadget.check (row : Gadget) : Bool :=
  let n := row.points.length
  let masks := BitSums.ofList row.points
  decide row.points.Nodup &&
    (popcountWide (masks.get 2) == n.choose 2) &&
    (popcountWide (masks.get 3) == n.choose 3) &&
    (popcountWide (masks.get 4) + row.deficit == n.choose 4)

/-- A checked row realizes its indicated cost and deficit. -/
theorem Gadget.sound {row : Gadget} (h : row.check = true) :
    HasDeficit row.points.length row.deficit := by
  simp only [Gadget.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, popcountWide_eq] at h
  obtain ⟨⟨⟨hnodup, h₂⟩, h₃⟩, h₄⟩ := h
  let G := row.points.toFinset.image Int.ofNat
  have hG : G.card = row.points.length := by
    dsimp only [G]
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, List.toFinset_card_of_nodup hnodup]
  refine ⟨G, hG, ⟨?_, ?_⟩⟩
  · intro j hj
    rcases j with _ | _ | _ | _ | j
    · simp [sums]
    · simp [sums_one]
    · rw [hG, BitSums.card_sums_ofList _ (by decide : 2 ≤ 4)]
      exact h₂
    · rw [hG, BitSums.card_sums_ofList _ (by decide : 3 ≤ 4)]
      exact h₃
    · omega
  · rw [hG, BitSums.card_sums_ofList _ (by decide : 4 ≤ 4)]
    omega

/-- All cost-deficit pairs extracted from checked rows are valid DP transitions. -/
theorem sound_of_checkRows {rows : List Gadget} (h : rows.all Gadget.check = true) :
    ∀ pair ∈ rows.map Gadget.costDeficit, HasDeficit pair.1 pair.2 := by
  intro pair hp
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hp
  exact Gadget.sound (List.all_eq_true.mp h row hr)

end Fourfold.DeficitCertificate
