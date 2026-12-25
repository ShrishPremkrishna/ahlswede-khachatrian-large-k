import Cert.DC13

/-! # Kernel checks of table C13: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1317 : rowsG tabC13 22424 160 10 = true := by decide +kernel
theorem rowsC1318 : rowsG tabC13 22424 170 10 = true := by decide +kernel
theorem rowsC1319 : rowsG tabC13 22424 180 10 = true := by decide +kernel
theorem rowsC1320 : rowsG tabC13 22424 190 10 = true := by decide +kernel

end AK
