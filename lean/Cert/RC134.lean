import Cert.DC13

/-! # Kernel checks of table C13: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1313 : rowsG tabC13 22424 120 10 = true := by decide +kernel
theorem rowsC1314 : rowsG tabC13 22424 130 10 = true := by decide +kernel
theorem rowsC1315 : rowsG tabC13 22424 140 10 = true := by decide +kernel
theorem rowsC1316 : rowsG tabC13 22424 150 10 = true := by decide +kernel

end AK
