import Cert.DC02

/-! # Kernel checks of table C02: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC025 : rowsG tabC02 18018 40 10 = true := by decide +kernel
theorem rowsC026 : rowsG tabC02 18018 50 9 = true := by decide +kernel

end AK
