module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval

/-!
# The restricted four-fold sumset spectrum

For a finite set of integers, count the distinct sums of its four-element subsets.
For every total size $k=m+r\ge4$, the first theorem determines which counts occur
when a set must contain a specified block of $m\ge1$ consecutive integers.
The other two theorems give the full interval with the block $[0,2]$ prescribed
and with no prescribed block. The theorem bodies here are deliberate placeholders.
-/

@[expose] public section

open scoped BigOperators

namespace Fourfold

open Finset

/-- The set of distinct sums of $j$ distinct elements of $A$. -/
def sums (j : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (A.powersetCard j).image (fun U => ∑ u ∈ U, u)

/-- The consecutive integers from zero through $m-1$. -/
def block (m : ℤ) : Finset ℤ := Icc 0 (m-1)

/-- The upper bound obtained by grouping four-element subsets by which of the $q$
points outside the fixed set $B$ they use. The coefficients count the choices of
outside points, and the final term counts subsets consisting only of outside points. -/
def weight (q : ℕ) (B : Finset ℤ) : ℤ :=
  ((sums 4 B).card : ℤ) + (q : ℤ) * (sums 3 B).card +
    (q.choose 2 : ℤ) * (sums 2 B).card + (q.choose 3 : ℤ) * B.card + q.choose 4

/-- For any starting point $a$, the counts for sets of size $m+r$ containing
$[a,a+m-1]$ are exactly the integers between the consecutive-set minimum and the
weighted block cap. Containing the block allows a longer consecutive run. -/
theorem consecutive_spectrum_exact (m r t : ℕ) (a : ℤ) (hm : 1 ≤ m) (hk : 4 ≤ m+r) :
    (∃ A : Finset ℤ, A.card = m+r ∧ Icc a (a + (m : ℤ) - 1) ⊆ A ∧ (sums 4 A).card = t) ↔
      4*(m+r)-15 ≤ t ∧ (t : ℤ) ≤ weight r (block m) := by
  sorry

/-- The counts for $k$-element integer sets containing $\{0,1,2\}$ are exactly the
integers from $4k-15$ through $\binom{k}{4}$, so every possible count is attained
by such a set. -/
theorem fourfold_spectrum_exact_with_three (k t : ℕ) (hk : 4 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ block 3 ⊆ A ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ k.choose 4 := by
  sorry

/-- The unrestricted four-fold spectrum over the integers for every $k\ge4$. -/
theorem fourfold_spectrum_exact (k t : ℕ) (hk : 4 ≤ k) :
    (∃ A : Finset ℤ, A.card = k ∧ (sums 4 A).card = t) ↔
      4*k-15 ≤ t ∧ t ≤ k.choose 4 := by
  sorry

end Fourfold
