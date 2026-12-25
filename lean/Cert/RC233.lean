import Cert.DC23

/-! # Kernel checks of table C23: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC239 : rowsG tabC23 21292 80 10 = true := by decide +kernel
theorem rowsC2310 : rowsG tabC23 21292 90 10 = true := by decide +kernel
theorem rowsC2311 : rowsG tabC23 21292 100 10 = true := by decide +kernel
theorem rowsC2312 : rowsG tabC23 21292 110 7 = true := by decide +kernel

end AK
