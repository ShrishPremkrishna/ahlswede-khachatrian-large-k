import Cert.DC19

/-! # Kernel checks of table C19: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC191 : rowsG tabC19 22233 0 10 = true := by decide +kernel
theorem rowsC192 : rowsG tabC19 22233 10 10 = true := by decide +kernel
theorem rowsC193 : rowsG tabC19 22233 20 10 = true := by decide +kernel
theorem rowsC194 : rowsG tabC19 22233 30 10 = true := by decide +kernel

end AK
