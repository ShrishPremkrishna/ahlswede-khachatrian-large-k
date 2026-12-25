import Cert.DC18

/-! # Kernel checks of table C18: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC185 : rowsG tabC18 21945 40 10 = true := by decide +kernel
theorem rowsC186 : rowsG tabC18 21945 50 10 = true := by decide +kernel
theorem rowsC187 : rowsG tabC18 21945 60 10 = true := by decide +kernel
theorem rowsC188 : rowsG tabC18 21945 70 10 = true := by decide +kernel

end AK
