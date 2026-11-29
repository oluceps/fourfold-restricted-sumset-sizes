module

public import Fourfold.SmallOutlierSpectra
import Fourfold.Certificates.SmallBlockRows1
import Fourfold.Certificates.SmallBlockRows2
import Fourfold.Certificates.SmallBlockRows3
import Fourfold.Certificates.SmallBlockRows4
import Fourfold.Certificates.SmallBlockRows5
import Fourfold.Certificates.SmallBlockRows6
import Fourfold.Certificates.SmallBlockRows7
import Fourfold.Certificates.SmallBlockRows8
import Fourfold.Certificates.SmallBlockRows9
import Fourfold.Certificates.SmallBlockRows10
import Fourfold.Certificates.SmallBlockRows11
import Fourfold.Certificates.SmallBlockRows12
import Fourfold.Certificates.SmallBlockRows13
import Fourfold.Certificates.SmallBlockRows14
import Fourfold.Certificates.SmallBlockRows15
import Fourfold.Certificates.SmallBlockRows16
import Fourfold.Certificates.SmallBlockRows17

/-!
# Finite starting layers for the short-block spectrum

At fixed total size, witnesses for the previous cap already contain a longer
block. The certificates supply all targets above that cap and through the
current physical cap. `smallBlockSpectra_of_finite` performs this induction
and uses the long-block results from `smallBlockCutoff` onward.
-/

public section

namespace Fourfold

open SmallBlock

/-- The upper layer of each short-block starting row is attained. -/
theorem smallBlockLayer_certificate (m r t : ℕ) (hm : 1 ≤ m) (hr₀ : 1 ≤ r) (hr : r ≤ 17)
    (hshort : m < smallBlockCutoff r) (hk : 4 ≤ m + r)
    (hprev : weight (r - 1) (block ((m : ℤ) + 1)) < (t : ℤ))
    (hhi : (t : ℤ) ≤ weight r (block m)) :
    ∃ A : Finset ℤ, A.card = m + r ∧ block m ⊆ A ∧ (sums 4 A).card = t := by
  have hlayer : Layer m r := by
    have hs : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨
        r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact layers1 (by omega) hshort
    · exact layers2 (by omega) hshort
    · exact layers3 hm hshort
    · exact layers4 hm hshort
    · exact layers5 hm hshort
    · exact layers6 hm hshort
    · exact layers7 hm hshort
    · exact layers8 hm hshort
    · exact layers9 hm hshort
    · exact layers10 hm hshort
    · exact layers11 hm hshort
    · exact layers12 hm hshort
    · exact layers13 hm hshort
    · exact layers14 hm hshort
    · exact layers15 hm hshort
    · exact layers16 hm hshort
    · exact layers17 hm hshort
  exact hlayer t (by simpa only [Nat.cast_add, Nat.cast_one] using hprev) hhi

end Fourfold
