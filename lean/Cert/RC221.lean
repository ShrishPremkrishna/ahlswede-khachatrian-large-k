import Cert.DC22

/-! # Kernel checks of table C22: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC221 : rowsG tabC22 21667 0 10 = true := by decide +kernel
theorem rowsC222 : rowsG tabC22 21667 10 10 = true := by decide +kernel
theorem rowsC223 : rowsG tabC22 21667 20 10 = true := by decide +kernel
theorem rowsC224 : rowsG tabC22 21667 30 10 = true := by decide +kernel

end AK
