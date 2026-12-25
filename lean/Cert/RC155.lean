import Cert.DC15

/-! # Kernel checks of table C15: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1517 : rowsG tabC15 22083 160 10 = true := by decide +kernel
theorem rowsC1518 : rowsG tabC15 22083 170 4 = true := by decide +kernel

end AK
