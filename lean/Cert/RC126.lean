import Cert.DC12

/-! # Kernel checks of table C12: rows from 200, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1221 : rowsG tabC12 22428 200 10 = true := by decide +kernel
theorem rowsC1222 : rowsG tabC12 22428 210 10 = true := by decide +kernel
theorem rowsC1223 : rowsG tabC12 22428 220 10 = true := by decide +kernel
theorem rowsC1224 : rowsG tabC12 22428 230 1 = true := by decide +kernel

end AK
