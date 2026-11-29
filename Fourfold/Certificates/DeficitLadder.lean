module

public import Fourfold.Certificates.DeficitProfile

/-! The two ladder rows from `data/fourth_deficits.txt`. -/

@[expose] public section

namespace Fourfold.DeficitCertificate

private def ladder37 : Gadget :=
  ⟨13857, [0, 1600, 1635, 2628, 2746, 4068, 4366, 7312, 7428, 8329, 8384, 8498,
    10364, 11793, 12255, 12616, 13654, 13911, 14582, 14992, 16197, 20075, 21352, 25330,
    25644, 29542, 31919, 32972, 33430, 34312, 35193, 37082, 37715, 39909, 41160, 41397,
    46185]⟩

set_option maxRecDepth 8192 in
private theorem ladder37_checked : ladder37.check = true := by decide +kernel

theorem ladder37_sound : HasDeficit 37 13857 := Gadget.sound ladder37_checked

private def ladder53 : Gadget :=
  ⟨89658, [0, 754, 10094, 12850, 17605, 17871, 22980, 24648, 33134, 42463, 42647, 44263,
    48607, 51089, 51968, 53437, 54185, 61647, 64459, 65684, 68300, 70165, 70739, 72882,
    74440, 74455, 75087, 75443, 75470, 75706, 76534, 79860, 82089, 94578, 100870, 110689,
    111150, 112479, 114270, 119401, 122932, 124947, 127088, 127200, 130632, 130848, 133567, 139979,
    140605, 143439, 145970, 147690, 148418]⟩

set_option maxRecDepth 8192 in
private theorem ladder53_checked : ladder53.check = true := by decide +kernel

theorem ladder53_sound : HasDeficit 53 89658 := Gadget.sound ladder53_checked

end Fourfold.DeficitCertificate
