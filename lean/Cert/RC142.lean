import Cert.DC14

/-! # Kernel checks of table C14: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC145 : rowsG tabC14 22253 40 10 = true := by decide +kernel
theorem rowsC146 : rowsG tabC14 22253 50 10 = true := by decide +kernel
theorem rowsC147 : rowsG tabC14 22253 60 10 = true := by decide +kernel
theorem rowsC148 : rowsG tabC14 22253 70 10 = true := by decide +kernel

end AK
