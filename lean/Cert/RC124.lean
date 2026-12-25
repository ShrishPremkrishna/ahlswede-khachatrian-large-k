import Cert.DC12

/-! # Kernel checks of table C12: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1213 : rowsG tabC12 22428 120 10 = true := by decide +kernel
theorem rowsC1214 : rowsG tabC12 22428 130 10 = true := by decide +kernel
theorem rowsC1215 : rowsG tabC12 22428 140 10 = true := by decide +kernel
theorem rowsC1216 : rowsG tabC12 22428 150 10 = true := by decide +kernel

end AK
