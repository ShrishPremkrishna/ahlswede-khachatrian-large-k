import Cert.DC28

/-! # Kernel checks of table C28: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC281 : rowsG tabC28 18409 0 10 = true := by decide +kernel
theorem rowsC282 : rowsG tabC28 18409 10 10 = true := by decide +kernel
theorem rowsC283 : rowsG tabC28 18409 20 10 = true := by decide +kernel
theorem rowsC284 : rowsG tabC28 18409 30 10 = true := by decide +kernel

end AK
