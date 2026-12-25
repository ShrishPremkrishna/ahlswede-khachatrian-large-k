import Cert.DC22

/-! # Kernel checks of table C22: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC2213 : rowsG tabC22 21667 120 10 = true := by decide +kernel
theorem rowsC2214 : rowsG tabC22 21667 130 10 = true := by decide +kernel
theorem rowsC2215 : rowsG tabC22 21667 140 10 = true := by decide +kernel
theorem rowsC2216 : rowsG tabC22 21667 150 10 = true := by decide +kernel

end AK
