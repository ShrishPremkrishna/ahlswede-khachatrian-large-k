import Cert.DC21

/-! # Kernel checks of table C21: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC219 : rowsG tabC21 22046 80 10 = true := by decide +kernel
theorem rowsC2110 : rowsG tabC21 22046 90 10 = true := by decide +kernel
theorem rowsC2111 : rowsG tabC21 22046 100 10 = true := by decide +kernel
theorem rowsC2112 : rowsG tabC21 22046 110 10 = true := by decide +kernel

end AK
