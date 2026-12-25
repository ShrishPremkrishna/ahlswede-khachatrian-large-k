import Cert.DC14

/-! # Kernel checks of table C14: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1413 : rowsG tabC14 22253 120 10 = true := by decide +kernel
theorem rowsC1414 : rowsG tabC14 22253 130 10 = true := by decide +kernel
theorem rowsC1415 : rowsG tabC14 22253 140 10 = true := by decide +kernel
theorem rowsC1416 : rowsG tabC14 22253 150 10 = true := by decide +kernel

end AK
