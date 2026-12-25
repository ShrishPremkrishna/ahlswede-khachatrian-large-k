import Cert.DP

/-! # Kernel checks of table P: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP13 : rowsG tabP 23068 120 10 = true := by decide +kernel
theorem rowsP14 : rowsG tabP 23068 130 10 = true := by decide +kernel
theorem rowsP15 : rowsG tabP 23068 140 10 = true := by decide +kernel
theorem rowsP16 : rowsG tabP 23068 150 10 = true := by decide +kernel

end AK
