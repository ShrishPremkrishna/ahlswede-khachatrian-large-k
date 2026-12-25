import Cert.DC26

/-! # Kernel checks of table C26: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC265 : rowsG tabC26 19824 40 10 = true := by decide +kernel
theorem rowsC266 : rowsG tabC26 19824 50 10 = true := by decide +kernel
theorem rowsC267 : rowsG tabC26 19824 60 10 = true := by decide +kernel
theorem rowsC268 : rowsG tabC26 19824 70 10 = true := by decide +kernel

end AK
