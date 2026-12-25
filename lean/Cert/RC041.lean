import Cert.DC04

/-! # Kernel checks of table C04: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC041 : rowsG tabC04 19365 0 10 = true := by decide +kernel
theorem rowsC042 : rowsG tabC04 19365 10 10 = true := by decide +kernel
theorem rowsC043 : rowsG tabC04 19365 20 10 = true := by decide +kernel
theorem rowsC044 : rowsG tabC04 19365 30 10 = true := by decide +kernel

end AK
