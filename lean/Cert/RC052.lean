import Cert.DC05

/-! # Kernel checks of table C05: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC055 : rowsG tabC05 19819 40 10 = true := by decide +kernel
theorem rowsC056 : rowsG tabC05 19819 50 10 = true := by decide +kernel
theorem rowsC057 : rowsG tabC05 19819 60 10 = true := by decide +kernel
theorem rowsC058 : rowsG tabC05 19819 70 10 = true := by decide +kernel

end AK
