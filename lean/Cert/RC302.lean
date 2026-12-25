import Cert.DC30

/-! # Kernel checks of table C30: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC305 : rowsG tabC30 16384 40 10 = true := by decide +kernel
theorem rowsC306 : rowsG tabC30 16384 50 9 = true := by decide +kernel

end AK
