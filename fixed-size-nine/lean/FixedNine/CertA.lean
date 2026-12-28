import FixedNine.Interval

/-!
# Certificates

`cert a k L U n`: complete components of order `a` (`0` for none), ranks from `k`, ratios from `L` to `U`.
-/

namespace FixedSize.Nine

theorem cert_1_0 : cert 1 542 (139 / 50) (491 / 25) 16 = true := by decide +kernel

theorem cert_1_3 : cert 1 1087 (21 / 100) (389 / 20) 16 = true := by decide +kernel

theorem cert_4_0 : cert 4 152 0 (81 / 4) 16 = true := by decide +kernel

theorem cert_5_0 : cert 5 104 (303 / 50) (2053 / 100) 16 = true := by decide +kernel

theorem cert_5_2 : cert 5 210 0 (401 / 20) 16 = true := by decide +kernel

theorem cert_7_0 : cert 7 189 (149 / 20) (2011 / 100) 16 = true := by decide +kernel

end FixedSize.Nine
