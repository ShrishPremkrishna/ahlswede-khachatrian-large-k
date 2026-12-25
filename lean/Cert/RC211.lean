import Cert.DC21

/-! # Kernel checks of table C21: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC211 : rowsG tabC21 22046 0 10 = true := by decide +kernel
theorem rowsC212 : rowsG tabC21 22046 10 10 = true := by decide +kernel
theorem rowsC213 : rowsG tabC21 22046 20 10 = true := by decide +kernel
theorem rowsC214 : rowsG tabC21 22046 30 10 = true := by decide +kernel

end AK
