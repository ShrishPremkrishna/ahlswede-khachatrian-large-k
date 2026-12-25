import Cert.DC30

/-! # Kernel checks of table C30: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC301 : rowsG tabC30 16384 0 10 = true := by decide +kernel
theorem rowsC302 : rowsG tabC30 16384 10 10 = true := by decide +kernel
theorem rowsC303 : rowsG tabC30 16384 20 10 = true := by decide +kernel
theorem rowsC304 : rowsG tabC30 16384 30 10 = true := by decide +kernel

end AK
