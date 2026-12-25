import Cert.DC22

/-! # Kernel checks of table C22: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC229 : rowsG tabC22 21667 80 10 = true := by decide +kernel
theorem rowsC2210 : rowsG tabC22 21667 90 10 = true := by decide +kernel
theorem rowsC2211 : rowsG tabC22 21667 100 10 = true := by decide +kernel
theorem rowsC2212 : rowsG tabC22 21667 110 10 = true := by decide +kernel

end AK
