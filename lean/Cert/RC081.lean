import Cert.DC08

/-! # Kernel checks of table C08: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC081 : rowsG tabC08 21198 0 10 = true := by decide +kernel
theorem rowsC082 : rowsG tabC08 21198 10 10 = true := by decide +kernel
theorem rowsC083 : rowsG tabC08 21198 20 10 = true := by decide +kernel
theorem rowsC084 : rowsG tabC08 21198 30 10 = true := by decide +kernel

end AK
