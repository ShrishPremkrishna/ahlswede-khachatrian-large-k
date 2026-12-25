import Cert.DC25

/-! # Kernel checks of table C25: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC255 : rowsG tabC25 20552 40 10 = true := by decide +kernel
theorem rowsC256 : rowsG tabC25 20552 50 10 = true := by decide +kernel
theorem rowsC257 : rowsG tabC25 20552 60 10 = true := by decide +kernel
theorem rowsC258 : rowsG tabC25 20552 70 10 = true := by decide +kernel

end AK
