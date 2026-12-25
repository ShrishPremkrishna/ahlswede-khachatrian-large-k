import Cert.DC16

/-! # Kernel checks of table C16: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC169 : rowsG tabC16 20803 80 10 = true := by decide +kernel
theorem rowsC1610 : rowsG tabC16 20803 90 10 = true := by decide +kernel
theorem rowsC1611 : rowsG tabC16 20803 100 10 = true := by decide +kernel
theorem rowsC1612 : rowsG tabC16 20803 110 7 = true := by decide +kernel

end AK
