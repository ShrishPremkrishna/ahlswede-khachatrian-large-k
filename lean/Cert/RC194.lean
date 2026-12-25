import Cert.DC19

/-! # Kernel checks of table C19: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1913 : rowsG tabC19 22233 120 10 = true := by decide +kernel
theorem rowsC1914 : rowsG tabC19 22233 130 10 = true := by decide +kernel
theorem rowsC1915 : rowsG tabC19 22233 140 10 = true := by decide +kernel
theorem rowsC1916 : rowsG tabC19 22233 150 10 = true := by decide +kernel

end AK
