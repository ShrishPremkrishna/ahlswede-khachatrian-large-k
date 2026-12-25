import Cert.DC12

/-! # Kernel checks of table C12: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC125 : rowsG tabC12 22428 40 10 = true := by decide +kernel
theorem rowsC126 : rowsG tabC12 22428 50 10 = true := by decide +kernel
theorem rowsC127 : rowsG tabC12 22428 60 10 = true := by decide +kernel
theorem rowsC128 : rowsG tabC12 22428 70 10 = true := by decide +kernel

end AK
