import Cert.DC13

/-! # Kernel checks of table C13: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC131 : rowsG tabC13 22424 0 10 = true := by decide +kernel
theorem rowsC132 : rowsG tabC13 22424 10 10 = true := by decide +kernel
theorem rowsC133 : rowsG tabC13 22424 20 10 = true := by decide +kernel
theorem rowsC134 : rowsG tabC13 22424 30 10 = true := by decide +kernel

end AK
