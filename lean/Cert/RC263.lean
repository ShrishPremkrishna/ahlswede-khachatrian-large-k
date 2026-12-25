import Cert.DC26

/-! # Kernel checks of table C26: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC269 : rowsG tabC26 19824 80 10 = true := by decide +kernel
theorem rowsC2610 : rowsG tabC26 19824 90 10 = true := by decide +kernel
theorem rowsC2611 : rowsG tabC26 19824 100 10 = true := by decide +kernel
theorem rowsC2612 : rowsG tabC26 19824 110 7 = true := by decide +kernel

end AK
