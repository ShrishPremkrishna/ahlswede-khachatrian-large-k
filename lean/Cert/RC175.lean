import Cert.DC17

/-! # Kernel checks of table C17: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1717 : rowsG tabC17 21372 160 10 = true := by decide +kernel
theorem rowsC1718 : rowsG tabC17 21372 170 4 = true := by decide +kernel

end AK
