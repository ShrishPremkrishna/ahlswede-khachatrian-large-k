import Cert.DC14

/-! # Kernel checks of table C14: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC149 : rowsG tabC14 22253 80 10 = true := by decide +kernel
theorem rowsC1410 : rowsG tabC14 22253 90 10 = true := by decide +kernel
theorem rowsC1411 : rowsG tabC14 22253 100 10 = true := by decide +kernel
theorem rowsC1412 : rowsG tabC14 22253 110 10 = true := by decide +kernel

end AK
