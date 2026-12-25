import Cert.DP

/-! # Kernel checks of table P: rows from 280, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP29 : rowsG tabP 23068 280 10 = true := by decide +kernel
theorem rowsP30 : rowsG tabP 23068 290 10 = true := by decide +kernel
theorem rowsP31 : rowsG tabP 23068 300 10 = true := by decide +kernel
theorem rowsP32 : rowsG tabP 23068 310 10 = true := by decide +kernel

end AK
