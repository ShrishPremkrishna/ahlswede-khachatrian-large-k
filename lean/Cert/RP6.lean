import Cert.DP

/-! # Kernel checks of table P: rows from 200, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP21 : rowsG tabP 23068 200 10 = true := by decide +kernel
theorem rowsP22 : rowsG tabP 23068 210 10 = true := by decide +kernel
theorem rowsP23 : rowsG tabP 23068 220 10 = true := by decide +kernel
theorem rowsP24 : rowsG tabP 23068 230 10 = true := by decide +kernel

end AK
