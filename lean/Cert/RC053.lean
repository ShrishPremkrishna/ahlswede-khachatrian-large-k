import Cert.DC05

/-! # Kernel checks of table C05: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC059 : rowsG tabC05 19819 80 10 = true := by decide +kernel
theorem rowsC0510 : rowsG tabC05 19819 90 10 = true := by decide +kernel
theorem rowsC0511 : rowsG tabC05 19819 100 10 = true := by decide +kernel
theorem rowsC0512 : rowsG tabC05 19819 110 7 = true := by decide +kernel

end AK
