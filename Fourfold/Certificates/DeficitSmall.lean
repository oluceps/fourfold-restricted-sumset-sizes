module

public import Fourfold.Certificates.DeficitCoverage
import Fourfold.Certificates.DeficitSmallRows1
import Fourfold.Certificates.DeficitSmallRows2
import Fourfold.Certificates.DeficitSmallRows3
import Fourfold.Certificates.DeficitSmallRows4

/-!
# The small-budget deficit certificate

The reachable masks check every required prefix for budgets 17 through 59.
At budget 60 the longer prefix supplies the base of the ladder construction.
-/

public section

namespace Fourfold.DeficitCertificate

private def smallRows : List Gadget := smallRows1 ++ smallRows2 ++ smallRows3 ++ smallRows4

private theorem smallRows_checked : smallRows.all Gadget.check = true := by
  simp only [smallRows, List.all_append, smallRows1_checked, smallRows2_checked,
    smallRows3_checked, smallRows4_checked, Bool.and_self]

private def required (q : ℕ) : ℕ :=
  if q = 60 then 13856 else if q < 17 then 0 else (q + 1) * q / 2

set_option maxRecDepth 8192 in
private theorem table_checked :
    checkTable (reachTable (smallRows.map Gadget.costDeficit) 60) 60 required = true := by
  decide +kernel

private theorem covers_required {q : ℕ} (hq : q ≤ 60) : Covers q (required q) :=
  covers_of_checkTable (sound_of_checkRows smallRows_checked) hq table_checked

theorem covers_small {q : ℕ} (hq : 17 ≤ q) (hlt : q < 60) : Covers q ((q + 1).choose 2) := by
  simpa only [required, ite_eq_right (Nat.ne_of_lt hlt), ite_eq_right (Nat.not_lt_of_ge hq),
    Nat.choose_two_right, Nat.add_sub_cancel] using covers_required hlt.le

theorem covers_60 : Covers 60 13856 := covers_required le_rfl

end Fourfold.DeficitCertificate
