import Cert.DC11

/-! # Kernel checks of table C11: rows from 200, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1121 : rowsG tabC11 22222 200 10 = true := by decide +kernel
theorem rowsC1122 : rowsG tabC11 22222 210 10 = true := by decide +kernel
theorem rowsC1123 : rowsG tabC11 22222 220 10 = true := by decide +kernel
theorem rowsC1124 : rowsG tabC11 22222 230 1 = true := by decide +kernel

end AK
