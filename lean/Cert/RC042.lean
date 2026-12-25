import Cert.DC04

/-! # Kernel checks of table C04: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC045 : rowsG tabC04 19365 40 10 = true := by decide +kernel
theorem rowsC046 : rowsG tabC04 19365 50 9 = true := by decide +kernel

end AK
