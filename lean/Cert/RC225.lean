import Cert.DC22

/-! # Kernel checks of table C22: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC2217 : rowsG tabC22 21667 160 10 = true := by decide +kernel
theorem rowsC2218 : rowsG tabC22 21667 170 4 = true := by decide +kernel

end AK
