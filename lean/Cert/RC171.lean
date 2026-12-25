import Cert.DC17

/-! # Kernel checks of table C17: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC171 : rowsG tabC17 21372 0 10 = true := by decide +kernel
theorem rowsC172 : rowsG tabC17 21372 10 10 = true := by decide +kernel
theorem rowsC173 : rowsG tabC17 21372 20 10 = true := by decide +kernel
theorem rowsC174 : rowsG tabC17 21372 30 10 = true := by decide +kernel

end AK
