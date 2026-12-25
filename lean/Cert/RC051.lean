import Cert.DC05

/-! # Kernel checks of table C05: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC051 : rowsG tabC05 19819 0 10 = true := by decide +kernel
theorem rowsC052 : rowsG tabC05 19819 10 10 = true := by decide +kernel
theorem rowsC053 : rowsG tabC05 19819 20 10 = true := by decide +kernel
theorem rowsC054 : rowsG tabC05 19819 30 10 = true := by decide +kernel

end AK
