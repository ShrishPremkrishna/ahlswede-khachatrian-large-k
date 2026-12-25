import Cert.DC06

/-! # Kernel checks of table C06: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC065 : rowsG tabC06 20276 40 10 = true := by decide +kernel
theorem rowsC066 : rowsG tabC06 20276 50 10 = true := by decide +kernel
theorem rowsC067 : rowsG tabC06 20276 60 10 = true := by decide +kernel
theorem rowsC068 : rowsG tabC06 20276 70 10 = true := by decide +kernel

end AK
