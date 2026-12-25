import Cert.DC22

/-! # Kernel checks of table C22: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC225 : rowsG tabC22 21667 40 10 = true := by decide +kernel
theorem rowsC226 : rowsG tabC22 21667 50 10 = true := by decide +kernel
theorem rowsC227 : rowsG tabC22 21667 60 10 = true := by decide +kernel
theorem rowsC228 : rowsG tabC22 21667 70 10 = true := by decide +kernel

end AK
