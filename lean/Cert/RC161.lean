import Cert.DC16

/-! # Kernel checks of table C16: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC161 : rowsG tabC16 20803 0 10 = true := by decide +kernel
theorem rowsC162 : rowsG tabC16 20803 10 10 = true := by decide +kernel
theorem rowsC163 : rowsG tabC16 20803 20 10 = true := by decide +kernel
theorem rowsC164 : rowsG tabC16 20803 30 10 = true := by decide +kernel

end AK
