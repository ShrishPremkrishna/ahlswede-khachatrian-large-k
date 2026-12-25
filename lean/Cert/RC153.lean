import Cert.DC15

/-! # Kernel checks of table C15: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC159 : rowsG tabC15 22083 80 10 = true := by decide +kernel
theorem rowsC1510 : rowsG tabC15 22083 90 10 = true := by decide +kernel
theorem rowsC1511 : rowsG tabC15 22083 100 10 = true := by decide +kernel
theorem rowsC1512 : rowsG tabC15 22083 110 10 = true := by decide +kernel

end AK
