module

public import Fourfold.Certificates.SmallBlockPart13At1
public import Fourfold.Certificates.SmallBlockPart13At43

public section

namespace Fourfold.SmallBlock

/-- All bounded layers in this table at outlier count 13. -/
theorem layers13 {m : ℕ} (hlo : 1 ≤ m) (hhi : m < 81) :
    Layer m 13 := by
  by_cases hc43 : m < 43
  · exact layers13At1 (by omega) hc43
  exact layers13At43 (by omega) hhi

end Fourfold.SmallBlock
