module

public import Fourfold.Certificates.SmallBlockPart16At1
public import Fourfold.Certificates.SmallBlockPart16At13
public import Fourfold.Certificates.SmallBlockPart16At25
public import Fourfold.Certificates.SmallBlockPart16At37
public import Fourfold.Certificates.SmallBlockPart16At49
public import Fourfold.Certificates.SmallBlockPart16At61
public import Fourfold.Certificates.SmallBlockPart16At73
public import Fourfold.Certificates.SmallBlockPart16At85
public import Fourfold.Certificates.SmallBlockPart16At97
public import Fourfold.Certificates.SmallBlockPart16At109
public import Fourfold.Certificates.SmallBlockPart16At121

public section

namespace Fourfold.SmallBlock

/-- All bounded layers in this table at outlier count 16. -/
theorem layers16 {m : ℕ} (hlo : 1 ≤ m) (hhi : m < 123) :
    Layer m 16 := by
  by_cases hc13 : m < 13
  · exact layers16At1 (by omega) hc13
  by_cases hc25 : m < 25
  · exact layers16At13 (by omega) hc25
  by_cases hc37 : m < 37
  · exact layers16At25 (by omega) hc37
  by_cases hc49 : m < 49
  · exact layers16At37 (by omega) hc49
  by_cases hc61 : m < 61
  · exact layers16At49 (by omega) hc61
  by_cases hc73 : m < 73
  · exact layers16At61 (by omega) hc73
  by_cases hc85 : m < 85
  · exact layers16At73 (by omega) hc85
  by_cases hc97 : m < 97
  · exact layers16At85 (by omega) hc97
  by_cases hc109 : m < 109
  · exact layers16At97 (by omega) hc109
  by_cases hc121 : m < 121
  · exact layers16At109 (by omega) hc121
  exact layers16At121 (by omega) hhi

end Fourfold.SmallBlock
