import Cert.DC24

/-! # Kernel checks of table C24: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC245 : rowsG tabC24 20920 40 10 = true := by decide +kernel
theorem rowsC246 : rowsG tabC24 20920 50 10 = true := by decide +kernel
theorem rowsC247 : rowsG tabC24 20920 60 10 = true := by decide +kernel
theorem rowsC248 : rowsG tabC24 20920 70 10 = true := by decide +kernel

end AK
