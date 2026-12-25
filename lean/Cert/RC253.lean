import Cert.DC25

/-! # Kernel checks of table C25: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC259 : rowsG tabC25 20552 80 10 = true := by decide +kernel
theorem rowsC2510 : rowsG tabC25 20552 90 10 = true := by decide +kernel
theorem rowsC2511 : rowsG tabC25 20552 100 10 = true := by decide +kernel
theorem rowsC2512 : rowsG tabC25 20552 110 7 = true := by decide +kernel

end AK
