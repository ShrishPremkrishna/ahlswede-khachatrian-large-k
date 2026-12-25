import Cert.DC26

/-! # Kernel checks of table C26: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC261 : rowsG tabC26 19824 0 10 = true := by decide +kernel
theorem rowsC262 : rowsG tabC26 19824 10 10 = true := by decide +kernel
theorem rowsC263 : rowsG tabC26 19824 20 10 = true := by decide +kernel
theorem rowsC264 : rowsG tabC26 19824 30 10 = true := by decide +kernel

end AK
