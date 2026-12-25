import Cert.DC17

/-! # Kernel checks of table C17: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC179 : rowsG tabC17 21372 80 10 = true := by decide +kernel
theorem rowsC1710 : rowsG tabC17 21372 90 10 = true := by decide +kernel
theorem rowsC1711 : rowsG tabC17 21372 100 10 = true := by decide +kernel
theorem rowsC1712 : rowsG tabC17 21372 110 10 = true := by decide +kernel

end AK
