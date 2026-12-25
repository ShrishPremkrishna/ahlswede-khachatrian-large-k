import Cert.DP

/-! # Kernel checks of table P: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP17 : rowsG tabP 23068 160 10 = true := by decide +kernel
theorem rowsP18 : rowsG tabP 23068 170 10 = true := by decide +kernel
theorem rowsP19 : rowsG tabP 23068 180 10 = true := by decide +kernel
theorem rowsP20 : rowsG tabP 23068 190 10 = true := by decide +kernel

end AK
