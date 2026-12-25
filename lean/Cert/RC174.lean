import Cert.DC17

/-! # Kernel checks of table C17: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1713 : rowsG tabC17 21372 120 10 = true := by decide +kernel
theorem rowsC1714 : rowsG tabC17 21372 130 10 = true := by decide +kernel
theorem rowsC1715 : rowsG tabC17 21372 140 10 = true := by decide +kernel
theorem rowsC1716 : rowsG tabC17 21372 150 10 = true := by decide +kernel

end AK
