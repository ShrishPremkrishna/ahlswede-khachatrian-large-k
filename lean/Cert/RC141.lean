import Cert.DC14

/-! # Kernel checks of table C14: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC141 : rowsG tabC14 22253 0 10 = true := by decide +kernel
theorem rowsC142 : rowsG tabC14 22253 10 10 = true := by decide +kernel
theorem rowsC143 : rowsG tabC14 22253 20 10 = true := by decide +kernel
theorem rowsC144 : rowsG tabC14 22253 30 10 = true := by decide +kernel

end AK
