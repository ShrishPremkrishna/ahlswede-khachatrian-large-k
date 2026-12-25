import Cert.DC14

/-! # Kernel checks of table C14: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1417 : rowsG tabC14 22253 160 10 = true := by decide +kernel
theorem rowsC1418 : rowsG tabC14 22253 170 10 = true := by decide +kernel
theorem rowsC1419 : rowsG tabC14 22253 180 10 = true := by decide +kernel
theorem rowsC1420 : rowsG tabC14 22253 190 10 = true := by decide +kernel

end AK
