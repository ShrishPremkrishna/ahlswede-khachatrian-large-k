import Cert.DC25

/-! # Kernel checks of table C25: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC251 : rowsG tabC25 20552 0 10 = true := by decide +kernel
theorem rowsC252 : rowsG tabC25 20552 10 10 = true := by decide +kernel
theorem rowsC253 : rowsG tabC25 20552 20 10 = true := by decide +kernel
theorem rowsC254 : rowsG tabC25 20552 30 10 = true := by decide +kernel

end AK
