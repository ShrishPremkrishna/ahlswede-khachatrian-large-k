import Cert.DC13

/-! # Kernel checks of table C13: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC139 : rowsG tabC13 22424 80 10 = true := by decide +kernel
theorem rowsC1310 : rowsG tabC13 22424 90 10 = true := by decide +kernel
theorem rowsC1311 : rowsG tabC13 22424 100 10 = true := by decide +kernel
theorem rowsC1312 : rowsG tabC13 22424 110 10 = true := by decide +kernel

end AK
