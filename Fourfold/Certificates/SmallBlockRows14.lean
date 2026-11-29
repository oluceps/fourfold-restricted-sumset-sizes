module

public import Fourfold.Certificates.SmallBlockPart14At1
public import Fourfold.Certificates.SmallBlockPart14At13
public import Fourfold.Certificates.SmallBlockPart14At25
public import Fourfold.Certificates.SmallBlockPart14At37
public import Fourfold.Certificates.SmallBlockPart14At49
public import Fourfold.Certificates.SmallBlockPart14At61
public import Fourfold.Certificates.SmallBlockPart14At73
public import Fourfold.Certificates.SmallBlockPart14At85

public section

namespace Fourfold.SmallBlock

/-- All bounded layers in this table at outlier count 14. -/
theorem layers14 {m : ℕ} (hlo : 1 ≤ m) (hhi : m < 94) :
    Layer m 14 := by
  by_cases hc13 : m < 13
  · exact layers14At1 (by omega) hc13
  by_cases hc25 : m < 25
  · exact layers14At13 (by omega) hc25
  by_cases hc37 : m < 37
  · exact layers14At25 (by omega) hc37
  by_cases hc49 : m < 49
  · exact layers14At37 (by omega) hc49
  by_cases hc61 : m < 61
  · exact layers14At49 (by omega) hc61
  by_cases hc73 : m < 73
  · exact layers14At61 (by omega) hc73
  by_cases hc85 : m < 85
  · exact layers14At73 (by omega) hc85
  exact layers14At85 (by omega) hhi

end Fourfold.SmallBlock
