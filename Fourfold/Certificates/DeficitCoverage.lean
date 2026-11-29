module

public import Fourfold.Deficit

/-!
# Budgeted deficit coverage

Separated union adds point costs and deficits. A one-bit at position `d` in a
budget mask certifies a pure deficit `d`, with separated singletons filling
any unused points.
-/

@[expose] public section

namespace Fourfold.DeficitCertificate

/-- A pure deficit realized by a set of exactly `q` points. -/
def HasDeficit (q d : ℕ) : Prop :=
  ∃ G : Finset ℤ, G.card = q ∧ PureFourDeficit G (d : ℤ)

theorem HasDeficit.zero (q : ℕ) : HasDeficit q 0 := exists_pureFourDeficit_zero q

theorem HasDeficit.mono {q r d : ℕ} (h : HasDeficit q d) (hqr : q ≤ r) : HasDeficit r d := by
  obtain ⟨G, hcard, hg⟩ := h
  exact exists_pureFourDeficit_pad hg (hcard ▸ hqr)

theorem HasDeficit.add {q r d e : ℕ} (h : HasDeficit q d) (h' : HasDeficit r e) :
    HasDeficit (q + r) (d + e) := by
  obtain ⟨G, hG, hg⟩ := h
  obtain ⟨H, hH, hh⟩ := h'
  obtain ⟨M, N, _, _, hc, hdef⟩ := exists_separatedUnion_add_deficits 0 hg hh
  exact ⟨separatedUnion G H M N, by rwa [hG, hH] at hc, by simpa only [Nat.cast_add] using hdef⟩

/-- Every deficit in `[0, top]` is realized at budget `q`. -/
def Covers (q top : ℕ) : Prop := ∀ d ≤ top, HasDeficit q d

/-- Padding covers the original interval and a separated copy covers its translate. -/
theorem Covers.join {q top cost deficit : ℕ} (h : Covers q top)
    (hg : HasDeficit cost deficit) (hgap : deficit ≤ top + 1) :
    Covers (q + cost) (top + deficit) := by
  intro d hd
  by_cases hsmall : d ≤ top
  · exact (h d hsmall).mono (Nat.le_add_right q cost)
  have hle : deficit ≤ d := by omega
  have ha := (h (d - deficit) (by omega)).add hg
  rwa [Nat.sub_add_cancel hle] at ha

/-- The same row can be appended repeatedly once its translate meets the covered interval. -/
theorem Covers.repeat {q top cost deficit : ℕ} (h : Covers q top)
    (hg : HasDeficit cost deficit) (hgap : deficit ≤ top + 1) (k : ℕ) :
    Covers (q + k * cost) (top + k * deficit) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [Nat.succ_mul, Nat.add_assoc] using ih.join hg (by omega)

/-- A mask certifies every deficit whose bit is set. -/
def MaskSound (q mask : ℕ) : Prop := ∀ d, mask.testBit d = true → HasDeficit q d

private theorem MaskSound.or {q a b : ℕ} (ha : MaskSound q a) (hb : MaskSound q b) :
    MaskSound q (a ||| b) := by
  intro d hd
  rw [Nat.testBit_or, Bool.or_eq_true] at hd
  exact hd.elim (ha d) (hb d)

private theorem MaskSound.shift {q m cost deficit : ℕ} (h : MaskSound q m)
    (hg : HasDeficit cost deficit) : MaskSound (q + cost) (m <<< deficit) := by
  intro d hd
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hd
  simpa only [Nat.sub_add_cancel hd.1] using (h (d - deficit) hd.2).add hg

private theorem MaskSound.mono {q r mask : ℕ} (h : MaskSound q mask) (hqr : q ≤ r) :
    MaskSound r mask := fun d hd => (h d hd).mono hqr

private theorem MaskSound.zero (q : ℕ) : MaskSound q 0 := by
  intro d hd
  simp at hd

/-- Check for every bit from zero through `top` by intersecting with a prefix mask. -/
def hasPrefix (mask top : ℕ) : Bool :=
  let bits := 2 ^ (top + 1) - 1
  (mask &&& bits) == bits

theorem MaskSound.covers {q mask top : ℕ} (h : MaskSound q mask)
    (hprefix : hasPrefix mask top = true) : Covers q top := by
  intro d hd
  have he : mask &&& (2 ^ (top + 1) - 1) = 2 ^ (top + 1) - 1 := by
    simpa only [hasPrefix, beq_iff_eq] using hprefix
  have hb := congrArg (fun m : ℕ => m.testBit d) he
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true (Nat.lt_succ_of_le hd),
    Bool.and_true] at hb
  exact h d hb

/-- Translate the mask at cost `cost - 1` steps back from the previous budget. -/
def rowMask (previous : List ℕ) (cost deficit : ℕ) : ℕ :=
  (previous[cost - 1]?.getD 0) <<< deficit

/-- Keep the preceding mask and include the translate for each affordable row. -/
def nextMask (rows : List (ℕ × ℕ)) (previous : List ℕ) : ℕ :=
  rows.foldl (fun acc (cost, deficit) => acc ||| rowMask previous cost deficit) (previous[0]?.getD 0)

/-- The reachable masks through budget `q`, in descending budget order. -/
def reachTable (rows : List (ℕ × ℕ)) : ℕ → List ℕ
  | 0 => [1]
  | q + 1 =>
    let previous := reachTable rows q
    nextMask rows previous :: previous

@[simp] theorem length_reachTable (rows : List (ℕ × ℕ)) (q : ℕ) :
    (reachTable rows q).length = q + 1 := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [reachTable, List.length_cons, ih]

/-- The mask at index `i` realizes deficits with `q - i` points. -/
private def TableSound (q : ℕ) (table : List ℕ) : Prop :=
  ∀ i m, table[i]? = some m → i ≤ q ∧ MaskSound (q - i) m

private theorem rowMask_sound {q : ℕ} {previous : List ℕ} (h : TableSound q previous)
    {cost deficit : ℕ} (hg : HasDeficit cost deficit) :
    MaskSound (q + 1) (rowMask previous cost deficit) := by
  unfold rowMask
  cases he : previous[cost - 1]? with
  | none => simp only [Option.getD_none, Nat.zero_shiftLeft]; exact MaskSound.zero _
  | some m =>
    have ⟨hi, hm⟩ := h _ _ he
    exact (hm.shift hg).mono (by omega)

private theorem fold_sound {q : ℕ} {previous : List ℕ} (h : TableSound q previous)
    {rows : List (ℕ × ℕ)} (hrows : ∀ row ∈ rows, HasDeficit row.1 row.2) {acc : ℕ}
    (ha : MaskSound (q + 1) acc) :
    MaskSound (q + 1) (rows.foldl (fun a (cost, deficit) => a ||| rowMask previous cost deficit) acc) := by
  induction rows generalizing acc with
  | nil => exact ha
  | cons row rows ih =>
    exact ih (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      (ha.or (rowMask_sound h (hrows row List.mem_cons_self)))

private theorem nextMask_sound {q : ℕ} {previous : List ℕ} (h : TableSound q previous)
    {rows : List (ℕ × ℕ)} (hrows : ∀ row ∈ rows, HasDeficit row.1 row.2) :
    MaskSound (q + 1) (nextMask rows previous) := by
  apply fold_sound h hrows
  cases he : previous[0]? with
  | none => exact MaskSound.zero _
  | some m => exact ((h _ _ he).2).mono (by omega)

private theorem reachTable_sound {rows : List (ℕ × ℕ)}
    (hrows : ∀ row ∈ rows, HasDeficit row.1 row.2) (q : ℕ) : TableSound q (reachTable rows q) := by
  intro i m hm
  induction q generalizing i m with
  | zero =>
    have hi : i = 0 := by
      cases i with
      | zero => rfl
      | succ i => simp [reachTable] at hm
    subst i
    simp only [reachTable, List.getElem?_cons_zero, Option.some.injEq] at hm
    subst m
    refine ⟨le_rfl, fun d hd => ?_⟩
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hd
    rw [hd]
    exact HasDeficit.zero _
  | succ q ih =>
    cases i with
    | zero =>
      simp only [reachTable, List.getElem?_cons_zero, Option.some.injEq] at hm
      exact ⟨Nat.zero_le _, hm ▸ nextMask_sound (fun i m h => ih i m h) hrows⟩
    | succ i =>
      simp only [reachTable, List.getElem?_cons_succ] at hm
      exact ⟨Nat.succ_le_succ (ih _ _ hm).1, by simpa using (ih _ _ hm).2⟩

/-- Check the required prefix at every budget in the table. -/
def checkTable (table : List ℕ) (q : ℕ) (required : ℕ → ℕ) : Bool :=
  table.zipIdx.all fun (mask, i) => hasPrefix mask (required (q - i))

/-- A checked table gives the corresponding interval of deficits at each budget. -/
theorem covers_of_checkTable {rows : List (ℕ × ℕ)}
    (hrows : ∀ row ∈ rows, HasDeficit row.1 row.2) {limit q : ℕ} (hq : q ≤ limit)
    {required : ℕ → ℕ} (h : checkTable (reachTable rows limit) limit required = true) :
    Covers q (required q) := by
  let i := limit - q
  let table := reachTable rows limit
  have hi : i < table.length := by simp [table, i]; omega
  let mask := table[i]
  have hm : table[i]? = some mask := List.getElem?_eq_getElem hi
  have hm' : (mask, i) ∈ table.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hm
  have hc : hasPrefix mask (required (limit - i)) = true := List.all_eq_true.mp h _ hm'
  have he : limit - i = q := Nat.sub_sub_self hq
  rw [he] at hc
  have hs := (reachTable_sound hrows limit i mask hm).2
  rw [he] at hs
  exact hs.covers hc

end Fourfold.DeficitCertificate
