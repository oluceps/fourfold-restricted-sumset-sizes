module

public import Fourfold.Certificates.SmallBlockPart15At1
public import Fourfold.Certificates.SmallBlockPart15At13
public import Fourfold.Certificates.SmallBlockPart15At25
public import Fourfold.Certificates.SmallBlockPart15At37
public import Fourfold.Certificates.SmallBlockPart15At49
public import Fourfold.Certificates.SmallBlockPart15At61
public import Fourfold.Certificates.SmallBlockPart15At73
public import Fourfold.Certificates.SmallBlockPart15At85
public import Fourfold.Certificates.SmallBlockPart15At97

public section

namespace Fourfold.SmallBlock

/-- All bounded layers in this table at outlier count 15. -/
theorem layers15 {m : ℕ} (hlo : 1 ≤ m) (hhi : m < 108) :
    Layer m 15 := by
  by_cases hc13 : m < 13
  · exact layers15At1 (by omega) hc13
  by_cases hc25 : m < 25
  · exact layers15At13 (by omega) hc25
  by_cases hc37 : m < 37
  · exact layers15At25 (by omega) hc37
  by_cases hc49 : m < 49
  · exact layers15At37 (by omega) hc49
  by_cases hc61 : m < 61
  · exact layers15At49 (by omega) hc61
  by_cases hc73 : m < 73
  · exact layers15At61 (by omega) hc73
  by_cases hc85 : m < 85
  · exact layers15At73 (by omega) hc85
  by_cases hc97 : m < 97
  · exact layers15At85 (by omega) hc97
  exact layers15At97 (by omega) hhi

end Fourfold.SmallBlock
