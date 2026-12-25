import Cert.DC21

/-! # Kernel checks of table C21: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC2113 : rowsG tabC21 22046 120 10 = true := by decide +kernel
theorem rowsC2114 : rowsG tabC21 22046 130 10 = true := by decide +kernel
theorem rowsC2115 : rowsG tabC21 22046 140 10 = true := by decide +kernel
theorem rowsC2116 : rowsG tabC21 22046 150 10 = true := by decide +kernel

end AK
