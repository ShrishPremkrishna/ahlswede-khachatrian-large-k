import Cert.DC12

/-! # Kernel checks of table C12: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC129 : rowsG tabC12 22428 80 10 = true := by decide +kernel
theorem rowsC1210 : rowsG tabC12 22428 90 10 = true := by decide +kernel
theorem rowsC1211 : rowsG tabC12 22428 100 10 = true := by decide +kernel
theorem rowsC1212 : rowsG tabC12 22428 110 10 = true := by decide +kernel

end AK
