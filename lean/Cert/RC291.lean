import Cert.DC29

/-! # Kernel checks of table C29: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC291 : rowsG tabC29 17720 0 10 = true := by decide +kernel
theorem rowsC292 : rowsG tabC29 17720 10 10 = true := by decide +kernel
theorem rowsC293 : rowsG tabC29 17720 20 10 = true := by decide +kernel
theorem rowsC294 : rowsG tabC29 17720 30 10 = true := by decide +kernel

end AK
