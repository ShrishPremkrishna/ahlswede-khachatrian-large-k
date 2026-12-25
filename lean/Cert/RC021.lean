import Cert.DC02

/-! # Kernel checks of table C02: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC021 : rowsG tabC02 18018 0 10 = true := by decide +kernel
theorem rowsC022 : rowsG tabC02 18018 10 10 = true := by decide +kernel
theorem rowsC023 : rowsG tabC02 18018 20 10 = true := by decide +kernel
theorem rowsC024 : rowsG tabC02 18018 30 10 = true := by decide +kernel

end AK
