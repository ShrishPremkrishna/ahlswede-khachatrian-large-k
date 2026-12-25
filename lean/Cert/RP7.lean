import Cert.DP

/-! # Kernel checks of table P: rows from 240, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP25 : rowsG tabP 23068 240 10 = true := by decide +kernel
theorem rowsP26 : rowsG tabP 23068 250 10 = true := by decide +kernel
theorem rowsP27 : rowsG tabP 23068 260 10 = true := by decide +kernel
theorem rowsP28 : rowsG tabP 23068 270 10 = true := by decide +kernel

end AK
