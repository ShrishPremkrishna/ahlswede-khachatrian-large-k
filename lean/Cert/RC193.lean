import Cert.DC19

/-! # Kernel checks of table C19: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC199 : rowsG tabC19 22233 80 10 = true := by decide +kernel
theorem rowsC1910 : rowsG tabC19 22233 90 10 = true := by decide +kernel
theorem rowsC1911 : rowsG tabC19 22233 100 10 = true := by decide +kernel
theorem rowsC1912 : rowsG tabC19 22233 110 10 = true := by decide +kernel

end AK
