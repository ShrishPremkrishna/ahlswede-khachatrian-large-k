import Cert.DC08

/-! # Kernel checks of table C08: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC089 : rowsG tabC08 21198 80 10 = true := by decide +kernel
theorem rowsC0810 : rowsG tabC08 21198 90 10 = true := by decide +kernel
theorem rowsC0811 : rowsG tabC08 21198 100 10 = true := by decide +kernel
theorem rowsC0812 : rowsG tabC08 21198 110 7 = true := by decide +kernel

end AK
