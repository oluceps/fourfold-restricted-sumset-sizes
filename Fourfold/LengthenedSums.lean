module

public import Fourfold.Basic

/-!
# Sumsets of the lengthened observed parent

Starting with `[18, n + 10]`, insert the two small points and then the five large
points in increasing order. At each step the restricted sums are an interval
with a few explicitly listed exceptions.
-/

public section

namespace Fourfold

open Finset

/-- The parent obtained by lengthening the interval in the observed ten-point example. -/
@[expose] def lengthenedParent (n : ℤ) : Finset ℤ :=
  insert (n + 24) (insert (n + 23) (insert (n + 19) (insert (n + 17)
    (insert (n + 14) (insert 0 (insert 2 (Icc 18 (n + 10))))))))

private structure Rows (A pairs triples quads : Finset ℤ) : Prop where
  two : sums 2 A = pairs
  three : sums 3 A = triples
  four : sums 4 A = quads

private theorem Rows.insert {A P T Q P' T' Q' : Finset ℤ} {v : ℤ} (h : Rows A P T Q)
    (hv : v ∉ A) (hp : P ∪ A.image (v + ·) = P') (ht : T ∪ P.image (v + ·) = T')
    (hq : Q ∪ T.image (v + ·) = Q') : Rows (insert v A) P' T' Q' where
  two := by rw [sums_insert (j := 1) hv, h.two, sums_one, hp]
  three := by rw [sums_insert (j := 2) hv, h.three, h.two, ht]
  four := by rw [sums_insert (j := 3) hv, h.four, h.three, hq]

/-- Test membership in a translate by subtracting the shift. -/
theorem mem_image_add_left_iff {A : Finset ℤ} {v x : ℤ} :
    x ∈ A.image (v + ·) ↔ x - v ∈ A := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using hy
  · exact fun hx => mem_image.mpr ⟨x - v, hx, by omega⟩

private theorem interval_rows {n : ℤ} (hn : 24 ≤ n) :
    Rows (Icc 18 (n + 10)) (Icc 37 (2 * n + 19)) (Icc 57 (3 * n + 27))
      (Icc 78 (4 * n + 34)) := by
  have hm : 7 ≤ n - 7 := by omega
  have hi : Icc 18 (n + 10) = (block (n - 7)).image (18 + ·) := by
    rw [block, image_add_icc]
    congr 1
    omega
  constructor <;> rw [hi, sums_image_add_left]
  · rw [block_two hm, image_add_icc]; congr 1; omega
  · rw [block_three hm, image_add_icc]; congr 1; omega
  · rw [block_four hm, image_add_icc]; congr 1; omega

-- An insertion leaves three equalities of unions of intervals and points.
-- Subtracting the inserted value tests membership in the translated row.
local macro "check_rows" : tactic => `(tactic|
  all_goals
    try ext x
    simp +zetaDelta only [mem_union, mem_image_add_left_iff, mem_insert, mem_singleton, mem_Icc]
    omega)

/-- The full intervals and the sparse upper fringes of the triples and four-sums. -/
theorem lengthened_sumsets {n : ℤ} (hn : 24 ≤ n) :
    sums 3 (lengthenedParent n) = Icc 20 (3 * n + 57) ∪
      {3*n+59, 3*n+60, 3*n+61, 3*n+64, 3*n+66} ∧
    sums 4 (lengthenedParent n) = Icc 39 (4 * n + 76) ∪ {4*n+78, 4*n+80, 4*n+83} := by
  let I := Icc 18 (n + 10)
  let L := insert 2 I
  let A := insert 0 L
  let B := insert (n + 14) A
  let C := insert (n + 17) B
  let D := insert (n + 19) C
  let E := insert (n + 23) D
  have hL : Rows L (Icc 20 (2*n+19)) (Icc 39 (3*n+27)) (Icc 59 (4*n+34)) := by
    apply (interval_rows hn).insert
    check_rows
  have hA : Rows A (insert 2 (Icc 18 (2*n+19))) (Icc 20 (3*n+27)) (Icc 39 (4*n+34)) := by
    apply hL.insert
    check_rows
  have hB : Rows B (insert 2 (Icc 18 (2*n+24))) (Icc 20 (3*n+33)) (Icc 39 (4*n+41)) := by
    apply hA.insert
    check_rows
  have hC : Rows C (insert 2 (insert (2*n+31) (Icc 18 (2*n+27))))
      (Icc 20 (3*n+41)) (Icc 39 (4*n+50)) := by
    apply hB.insert
    check_rows
  have hD : Rows D (insert 2 (Icc 18 (2*n+29) ∪ {2*n+31, 2*n+33, 2*n+36}))
      (insert (3*n+50) (Icc 20 (3*n+46))) (Icc 39 (4*n+60)) := by
    apply hC.insert
    check_rows
  have hE : Rows E (insert 2 (Icc 18 (2*n+33) ∪ {2*n+36, 2*n+37, 2*n+40, 2*n+42}))
      (Icc 20 (3*n+52) ∪ {3*n+54, 3*n+56, 3*n+59}) (insert (4*n+73) (Icc 39 (4*n+69))) := by
    apply hD.insert
    check_rows
  have hv : n + 24 ∉ E := by
    simp only [E, D, C, B, A, L, I, mem_insert, mem_Icc]
    omega
  change sums 3 (insert (n + 24) E) = _ ∧ sums 4 (insert (n + 24) E) = _
  rw [sums_insert (j := 2) hv, sums_insert (j := 3) hv, hE.three, hE.two, hE.four]
  constructor <;> check_rows

end Fourfold
