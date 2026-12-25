import Cert.DC11

/-! # Kernel checks of table C11: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC111 : rowsG tabC11 22222 0 10 = true := by decide +kernel
theorem rowsC112 : rowsG tabC11 22222 10 10 = true := by decide +kernel
theorem rowsC113 : rowsG tabC11 22222 20 10 = true := by decide +kernel
theorem rowsC114 : rowsG tabC11 22222 30 10 = true := by decide +kernel

end AK
