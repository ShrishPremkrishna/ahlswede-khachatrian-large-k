import Cert.DC14

/-! # Kernel checks of table C14: rows from 200, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1421 : rowsG tabC14 22253 200 10 = true := by decide +kernel
theorem rowsC1422 : rowsG tabC14 22253 210 10 = true := by decide +kernel
theorem rowsC1423 : rowsG tabC14 22253 220 10 = true := by decide +kernel
theorem rowsC1424 : rowsG tabC14 22253 230 1 = true := by decide +kernel

end AK
