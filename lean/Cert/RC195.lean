import Cert.DC19

/-! # Kernel checks of table C19: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1917 : rowsG tabC19 22233 160 10 = true := by decide +kernel
theorem rowsC1918 : rowsG tabC19 22233 170 4 = true := by decide +kernel

end AK
