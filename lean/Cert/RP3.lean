import Cert.DP

/-! # Kernel checks of table P: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP9 : rowsG tabP 23068 80 10 = true := by decide +kernel
theorem rowsP10 : rowsG tabP 23068 90 10 = true := by decide +kernel
theorem rowsP11 : rowsG tabP 23068 100 10 = true := by decide +kernel
theorem rowsP12 : rowsG tabP 23068 110 10 = true := by decide +kernel

end AK
