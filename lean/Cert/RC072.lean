import Cert.DC07

/-! # Kernel checks of table C07: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC075 : rowsG tabC07 20736 40 10 = true := by decide +kernel
theorem rowsC076 : rowsG tabC07 20736 50 10 = true := by decide +kernel
theorem rowsC077 : rowsG tabC07 20736 60 10 = true := by decide +kernel
theorem rowsC078 : rowsG tabC07 20736 70 10 = true := by decide +kernel

end AK
