import Cert.DC19

/-! # Kernel checks of table C19: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC195 : rowsG tabC19 22233 40 10 = true := by decide +kernel
theorem rowsC196 : rowsG tabC19 22233 50 10 = true := by decide +kernel
theorem rowsC197 : rowsG tabC19 22233 60 10 = true := by decide +kernel
theorem rowsC198 : rowsG tabC19 22233 70 10 = true := by decide +kernel

end AK
