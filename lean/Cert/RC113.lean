import Cert.DC11

/-! # Kernel checks of table C11: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC119 : rowsG tabC11 22222 80 10 = true := by decide +kernel
theorem rowsC1110 : rowsG tabC11 22222 90 10 = true := by decide +kernel
theorem rowsC1111 : rowsG tabC11 22222 100 10 = true := by decide +kernel
theorem rowsC1112 : rowsG tabC11 22222 110 10 = true := by decide +kernel

end AK
