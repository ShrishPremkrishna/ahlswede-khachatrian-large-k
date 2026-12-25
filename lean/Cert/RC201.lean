import Cert.DC20

/-! # Kernel checks of table C20: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC201 : rowsG tabC20 22274 0 10 = true := by decide +kernel
theorem rowsC202 : rowsG tabC20 22274 10 10 = true := by decide +kernel
theorem rowsC203 : rowsG tabC20 22274 20 10 = true := by decide +kernel
theorem rowsC204 : rowsG tabC20 22274 30 10 = true := by decide +kernel

end AK
