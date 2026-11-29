module

public import Fourfold.Certificates.SmallBlockPart17At1
public import Fourfold.Certificates.SmallBlockPart17At13
public import Fourfold.Certificates.SmallBlockPart17At25
public import Fourfold.Certificates.SmallBlockPart17At37
public import Fourfold.Certificates.SmallBlockPart17At49
public import Fourfold.Certificates.SmallBlockPart17At61
public import Fourfold.Certificates.SmallBlockPart17At73
public import Fourfold.Certificates.SmallBlockPart17At85
public import Fourfold.Certificates.SmallBlockPart17At97
public import Fourfold.Certificates.SmallBlockPart17At109
public import Fourfold.Certificates.SmallBlockPart17At121
public import Fourfold.Certificates.SmallBlockPart17At133

public section

namespace Fourfold.SmallBlock

/-- All bounded layers in this table at outlier count 17. -/
theorem layers17 {m : ℕ} (hlo : 1 ≤ m) (hhi : m < 139) :
    Layer m 17 := by
  by_cases hc13 : m < 13
  · exact layers17At1 (by omega) hc13
  by_cases hc25 : m < 25
  · exact layers17At13 (by omega) hc25
  by_cases hc37 : m < 37
  · exact layers17At25 (by omega) hc37
  by_cases hc49 : m < 49
  · exact layers17At37 (by omega) hc49
  by_cases hc61 : m < 61
  · exact layers17At49 (by omega) hc61
  by_cases hc73 : m < 73
  · exact layers17At61 (by omega) hc73
  by_cases hc85 : m < 85
  · exact layers17At73 (by omega) hc85
  by_cases hc97 : m < 97
  · exact layers17At85 (by omega) hc97
  by_cases hc109 : m < 109
  · exact layers17At97 (by omega) hc109
  by_cases hc121 : m < 121
  · exact layers17At109 (by omega) hc121
  by_cases hc133 : m < 133
  · exact layers17At121 (by omega) hc133
  exact layers17At133 (by omega) hhi

end Fourfold.SmallBlock
