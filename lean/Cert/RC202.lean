import Cert.DC20

/-! # Kernel checks of table C20: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC205 : rowsG tabC20 22274 40 10 = true := by decide +kernel
theorem rowsC206 : rowsG tabC20 22274 50 10 = true := by decide +kernel
theorem rowsC207 : rowsG tabC20 22274 60 10 = true := by decide +kernel
theorem rowsC208 : rowsG tabC20 22274 70 10 = true := by decide +kernel

end AK
