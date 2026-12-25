import Cert.DC29

/-! # Kernel checks of table C29: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC295 : rowsG tabC29 17720 40 10 = true := by decide +kernel
theorem rowsC296 : rowsG tabC29 17720 50 9 = true := by decide +kernel

end AK
