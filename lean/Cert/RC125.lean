import Cert.DC12

/-! # Kernel checks of table C12: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1217 : rowsG tabC12 22428 160 10 = true := by decide +kernel
theorem rowsC1218 : rowsG tabC12 22428 170 10 = true := by decide +kernel
theorem rowsC1219 : rowsG tabC12 22428 180 10 = true := by decide +kernel
theorem rowsC1220 : rowsG tabC12 22428 190 10 = true := by decide +kernel

end AK
