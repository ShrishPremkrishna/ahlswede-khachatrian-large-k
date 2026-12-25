import Cert.DC12

/-! # Kernel checks of table C12: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC121 : rowsG tabC12 22428 0 10 = true := by decide +kernel
theorem rowsC122 : rowsG tabC12 22428 10 10 = true := by decide +kernel
theorem rowsC123 : rowsG tabC12 22428 20 10 = true := by decide +kernel
theorem rowsC124 : rowsG tabC12 22428 30 10 = true := by decide +kernel

end AK
