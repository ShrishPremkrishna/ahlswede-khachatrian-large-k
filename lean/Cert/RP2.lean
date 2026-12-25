import Cert.DP

/-! # Kernel checks of table P: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP5 : rowsG tabP 23068 40 10 = true := by decide +kernel
theorem rowsP6 : rowsG tabP 23068 50 10 = true := by decide +kernel
theorem rowsP7 : rowsG tabP 23068 60 10 = true := by decide +kernel
theorem rowsP8 : rowsG tabP 23068 70 10 = true := by decide +kernel

end AK
