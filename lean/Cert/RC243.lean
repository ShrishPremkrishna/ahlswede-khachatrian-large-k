import Cert.DC24

/-! # Kernel checks of table C24: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC249 : rowsG tabC24 20920 80 10 = true := by decide +kernel
theorem rowsC2410 : rowsG tabC24 20920 90 10 = true := by decide +kernel
theorem rowsC2411 : rowsG tabC24 20920 100 10 = true := by decide +kernel
theorem rowsC2412 : rowsG tabC24 20920 110 7 = true := by decide +kernel

end AK
