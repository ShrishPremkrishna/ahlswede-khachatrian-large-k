import Cert.DC15

/-! # Kernel checks of table C15: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC151 : rowsG tabC15 22083 0 10 = true := by decide +kernel
theorem rowsC152 : rowsG tabC15 22083 10 10 = true := by decide +kernel
theorem rowsC153 : rowsG tabC15 22083 20 10 = true := by decide +kernel
theorem rowsC154 : rowsG tabC15 22083 30 10 = true := by decide +kernel

end AK
