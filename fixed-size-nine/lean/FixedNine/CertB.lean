import FixedNine.Interval

/-!
# Certificates

`cert a k L U n`: complete components of order `a` (`0` for none), ranks from `k`, ratios from `L` to `U`.
-/

namespace FixedSize.Nine

theorem cert_1_1 : cert 1 874 (29 / 50) (39 / 2) 16 = true := by decide +kernel

theorem cert_5_1 : cert 5 138 (14 / 25) (2031 / 100) 16 = true := by decide +kernel

theorem cert_6_0 : cert 6 138 (1061 / 100) (2031 / 100) 16 = true := by decide +kernel

theorem cert_7_1 : cert 7 227 (27 / 50) (2001 / 100) 16 = true := by decide +kernel

theorem cert_7_2 : cert 7 376 0 (1977 / 100) 16 = true := by decide +kernel

theorem cert_9_0 : cert 9 313 (11 / 20) (397 / 20) 16 = true := by decide +kernel

end FixedSize.Nine
