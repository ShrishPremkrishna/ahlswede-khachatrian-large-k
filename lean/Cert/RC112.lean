import Cert.DC11

/-! # Kernel checks of table C11: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC115 : rowsG tabC11 22222 40 10 = true := by decide +kernel
theorem rowsC116 : rowsG tabC11 22222 50 10 = true := by decide +kernel
theorem rowsC117 : rowsG tabC11 22222 60 10 = true := by decide +kernel
theorem rowsC118 : rowsG tabC11 22222 70 10 = true := by decide +kernel

end AK
