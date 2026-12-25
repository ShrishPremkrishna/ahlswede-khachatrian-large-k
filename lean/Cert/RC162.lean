import Cert.DC16

/-! # Kernel checks of table C16: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC165 : rowsG tabC16 20803 40 10 = true := by decide +kernel
theorem rowsC166 : rowsG tabC16 20803 50 10 = true := by decide +kernel
theorem rowsC167 : rowsG tabC16 20803 60 10 = true := by decide +kernel
theorem rowsC168 : rowsG tabC16 20803 70 10 = true := by decide +kernel

end AK
