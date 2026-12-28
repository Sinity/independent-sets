import FixedNine.Interval

/-!
# Certificates

`cert a k L U n`: complete components of order `a` (`0` for none), ranks from `k`, ratios from `L` to `U`.
-/

namespace FixedSize.Nine

theorem cert_0_0 : cert 0 100 0 (2057 / 100) 16 = true := by decide +kernel

theorem cert_1_4 : cert 1 1094 0 (389 / 20) 16 = true := by decide +kernel

theorem cert_2_0 : cert 2 311 0 (397 / 20) 16 = true := by decide +kernel

theorem cert_6_1 : cert 6 142 (369 / 50) (2029 / 100) 16 = true := by decide +kernel

theorem cert_6_3 : cert 6 224 0 (2001 / 100) 16 = true := by decide +kernel

theorem cert_9_1 : cert 9 616 0 (98 / 5) 16 = true := by decide +kernel

end FixedSize.Nine
