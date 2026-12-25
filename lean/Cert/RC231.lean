import Cert.DC23

/-! # Kernel checks of table C23: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC231 : rowsG tabC23 21292 0 10 = true := by decide +kernel
theorem rowsC232 : rowsG tabC23 21292 10 10 = true := by decide +kernel
theorem rowsC233 : rowsG tabC23 21292 20 10 = true := by decide +kernel
theorem rowsC234 : rowsG tabC23 21292 30 10 = true := by decide +kernel

end AK
