import Cert.DC06

/-! # Kernel checks of table C06: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC069 : rowsG tabC06 20276 80 10 = true := by decide +kernel
theorem rowsC0610 : rowsG tabC06 20276 90 10 = true := by decide +kernel
theorem rowsC0611 : rowsG tabC06 20276 100 10 = true := by decide +kernel
theorem rowsC0612 : rowsG tabC06 20276 110 7 = true := by decide +kernel

end AK
