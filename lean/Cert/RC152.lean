import Cert.DC15

/-! # Kernel checks of table C15: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC155 : rowsG tabC15 22083 40 10 = true := by decide +kernel
theorem rowsC156 : rowsG tabC15 22083 50 10 = true := by decide +kernel
theorem rowsC157 : rowsG tabC15 22083 60 10 = true := by decide +kernel
theorem rowsC158 : rowsG tabC15 22083 70 10 = true := by decide +kernel

end AK
