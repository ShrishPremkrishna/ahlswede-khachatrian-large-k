import Cert.DC13

/-! # Kernel checks of table C13: rows from 200, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1321 : rowsG tabC13 22424 200 10 = true := by decide +kernel
theorem rowsC1322 : rowsG tabC13 22424 210 10 = true := by decide +kernel
theorem rowsC1323 : rowsG tabC13 22424 220 10 = true := by decide +kernel
theorem rowsC1324 : rowsG tabC13 22424 230 1 = true := by decide +kernel

end AK
