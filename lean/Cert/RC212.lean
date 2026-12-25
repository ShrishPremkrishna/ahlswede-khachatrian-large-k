import Cert.DC21

/-! # Kernel checks of table C21: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC215 : rowsG tabC21 22046 40 10 = true := by decide +kernel
theorem rowsC216 : rowsG tabC21 22046 50 10 = true := by decide +kernel
theorem rowsC217 : rowsG tabC21 22046 60 10 = true := by decide +kernel
theorem rowsC218 : rowsG tabC21 22046 70 10 = true := by decide +kernel

end AK
