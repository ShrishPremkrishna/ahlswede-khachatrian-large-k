import Cert.DC11

/-! # Kernel checks of table C11: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1117 : rowsG tabC11 22222 160 10 = true := by decide +kernel
theorem rowsC1118 : rowsG tabC11 22222 170 10 = true := by decide +kernel
theorem rowsC1119 : rowsG tabC11 22222 180 10 = true := by decide +kernel
theorem rowsC1120 : rowsG tabC11 22222 190 10 = true := by decide +kernel

end AK
