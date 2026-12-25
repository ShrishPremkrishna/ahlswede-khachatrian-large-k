import Cert.DC23

/-! # Kernel checks of table C23: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC235 : rowsG tabC23 21292 40 10 = true := by decide +kernel
theorem rowsC236 : rowsG tabC23 21292 50 10 = true := by decide +kernel
theorem rowsC237 : rowsG tabC23 21292 60 10 = true := by decide +kernel
theorem rowsC238 : rowsG tabC23 21292 70 10 = true := by decide +kernel

end AK
