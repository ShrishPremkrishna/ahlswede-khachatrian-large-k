import Cert.DC21

/-! # Kernel checks of table C21: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC2117 : rowsG tabC21 22046 160 10 = true := by decide +kernel
theorem rowsC2118 : rowsG tabC21 22046 170 4 = true := by decide +kernel

end AK
