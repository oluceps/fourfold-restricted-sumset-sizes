module

public import Fourfold.Selection
public import Fourfold.Stages
public import Fourfold.Endpoint
public import Fourfold.Extension

public section

namespace Fourfold

open Finset

/-- Every target in the lower band has a witness containing the normalized interval. -/
theorem block_lower_band {m t : ℤ} (hm : 7 ≤ m) (hlo : 4*m+1 ≤ t) (hhi : t ≤ 26*m-37) :
    ∃ A : Finset ℤ, (A.card : ℤ) = m+4 ∧ block m ⊆ A ∧ ((sums 4 A).card : ℤ) = t := by
  have extend (p q r : ℤ) (hp : 0 < p) (hq : p < q) (hr : q < r)
      (hfour : sums 4 (parent m p q r) = Icc (-p-q-r) (4*m-10))
      (lower : 4*m+p+q+r-5 ≤ t)
      (upper : t ≤ 4*m+p+q+r-9 + ((sums 3 (parent m p q r)).card : ℤ)) :
      ∃ A : Finset ℤ, (A.card : ℤ) = m+4 ∧ block m ⊆ A ∧ ((sums 4 A).card : ℤ) = t := by
    have count : ((sums 4 (parent m p q r)).card : ℤ) = 4*m+p+q+r-9 := by
      rw [hfour, Int.card_Icc]
      omega
    obtain ⟨u, hu, hs⟩ := parent_right_extension hm hp hq hr hfour (t := t) (by omega) (by omega)
    obtain ⟨hc, hb⟩ := child_structure hm hp hq hr hu
    exact ⟨_, hc, hb, hs⟩
  apply select_stage hlo
  · intro p hp hp' hl hh
    have := parent_three_seven hm p (p+1) (p+2)
    exact extend p (p+1) (p+2) (by omega) (by omega) (by omega)
      (stage_one m p hm hp hp') (by omega) (by omega)
  · intro q hq hq' hl hh
    have := parent_three_seven hm (m-1) q (q+1)
    exact extend (m-1) q (q+1) (by omega) (by omega) (by omega)
      (stage_two m q hm hq hq') (by omega) (by omega)
  · intro r hr hr' hl hh
    have := parent_three_seven hm (m-1) (3*m-4) r
    exact extend (m-1) (3*m-4) r (by omega) (by omega) (by omega)
      (stage_three m r hm hr hr') (by omega) (by omega)
  · intro hl
    have := endpoint_three m hm
    exact extend (m-1) (3*m-4) (7*m-11) (by omega) (by omega) (by omega)
      (stage_three m (7*m-11) hm (by omega) (by omega)) (by omega) (by omega)

/-- For `k ≥ 11`, all cardinalities in `[4k−15, 26k−141]` are attainable by a set
containing `k−4` consecutive integers. Natural subtractions are exact in this range. -/
theorem fourfold_lower_band (k t : ℕ) (hk : 11 ≤ k) (hl : 4*k-15 ≤ t) (hu : t ≤ 26*k-141) :
    ∃ A : Finset ℤ, A.card = k ∧ Icc 0 ((k : ℤ)-5) ⊆ A ∧ (sums 4 A).card = t := by
  obtain ⟨A, hA, hI, ht⟩ := block_lower_band (m := (k : ℤ)-4) (t := (t : ℤ))
    (by omega) (by omega) (by omega)
  refine ⟨A, by omega, ?_, by omega⟩
  intro x hx
  apply hI
  simp only [block, mem_Icc] at hx ⊢
  omega

end Fourfold
