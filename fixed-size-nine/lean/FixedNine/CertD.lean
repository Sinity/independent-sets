import FixedNine.Interval

/-!
# Certificates

`cert a k L U n`: complete components of order `a` (`0` for none), ranks from `k`, ratios from `L` to `U`.
-/

namespace FixedSize.Nine

theorem cert_1_2 : cert 1 1056 (7 / 25) (389 / 20) 16 = true := by decide +kernel

theorem cert_3_0 : cert 3 221 0 (1001 / 50) 16 = true := by decide +kernel

theorem cert_6_2 : cert 6 168 (61 / 20) (1009 / 50) 16 = true := by decide +kernel

theorem cert_8_0 : cert 8 249 (553 / 100) (499 / 25) 16 = true := by decide +kernel

theorem cert_8_1 : cert 8 335 0 (991 / 50) 16 = true := by decide +kernel

theorem cert_10_0 : cert 10 382 0 (1977 / 100) 16 = true := by decide +kernel

end FixedSize.Nine
