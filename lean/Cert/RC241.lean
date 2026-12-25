import Cert.DC24

/-! # Kernel checks of table C24: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC241 : rowsG tabC24 20920 0 10 = true := by decide +kernel
theorem rowsC242 : rowsG tabC24 20920 10 10 = true := by decide +kernel
theorem rowsC243 : rowsG tabC24 20920 20 10 = true := by decide +kernel
theorem rowsC244 : rowsG tabC24 20920 30 10 = true := by decide +kernel

end AK
