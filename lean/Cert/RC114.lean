import Cert.DC11

/-! # Kernel checks of table C11: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1113 : rowsG tabC11 22222 120 10 = true := by decide +kernel
theorem rowsC1114 : rowsG tabC11 22222 130 10 = true := by decide +kernel
theorem rowsC1115 : rowsG tabC11 22222 140 10 = true := by decide +kernel
theorem rowsC1116 : rowsG tabC11 22222 150 10 = true := by decide +kernel

end AK
