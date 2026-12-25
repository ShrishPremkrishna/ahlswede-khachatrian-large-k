import Cert.DC06

/-! # Kernel checks of table C06: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC061 : rowsG tabC06 20276 0 10 = true := by decide +kernel
theorem rowsC062 : rowsG tabC06 20276 10 10 = true := by decide +kernel
theorem rowsC063 : rowsG tabC06 20276 20 10 = true := by decide +kernel
theorem rowsC064 : rowsG tabC06 20276 30 10 = true := by decide +kernel

end AK
