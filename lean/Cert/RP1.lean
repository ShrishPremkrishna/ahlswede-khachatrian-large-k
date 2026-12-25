import Cert.DP

/-! # Kernel checks of table P: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP1 : rowsG tabP 23068 0 10 = true := by decide +kernel
theorem rowsP2 : rowsG tabP 23068 10 10 = true := by decide +kernel
theorem rowsP3 : rowsG tabP 23068 20 10 = true := by decide +kernel
theorem rowsP4 : rowsG tabP 23068 30 10 = true := by decide +kernel

end AK
