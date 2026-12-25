import Cert.DC28

/-! # Kernel checks of table C28: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC285 : rowsG tabC28 18409 40 10 = true := by decide +kernel
theorem rowsC286 : rowsG tabC28 18409 50 9 = true := by decide +kernel

end AK
