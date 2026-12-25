import Cert.DC15

/-! # Kernel checks of table C15: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1513 : rowsG tabC15 22083 120 10 = true := by decide +kernel
theorem rowsC1514 : rowsG tabC15 22083 130 10 = true := by decide +kernel
theorem rowsC1515 : rowsG tabC15 22083 140 10 = true := by decide +kernel
theorem rowsC1516 : rowsG tabC15 22083 150 10 = true := by decide +kernel

end AK
