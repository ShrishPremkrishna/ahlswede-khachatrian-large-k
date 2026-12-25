import Cert.DP

/-! # Kernel checks of table P: rows from 320, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsP33 : rowsG tabP 23068 320 10 = true := by decide +kernel
theorem rowsP34 : rowsG tabP 23068 330 10 = true := by decide +kernel
theorem rowsP35 : rowsG tabP 23068 340 6 = true := by decide +kernel

end AK
