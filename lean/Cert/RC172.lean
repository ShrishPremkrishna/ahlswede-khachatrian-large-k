import Cert.DC17

/-! # Kernel checks of table C17: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC175 : rowsG tabC17 21372 40 10 = true := by decide +kernel
theorem rowsC176 : rowsG tabC17 21372 50 10 = true := by decide +kernel
theorem rowsC177 : rowsG tabC17 21372 60 10 = true := by decide +kernel
theorem rowsC178 : rowsG tabC17 21372 70 10 = true := by decide +kernel

end AK
