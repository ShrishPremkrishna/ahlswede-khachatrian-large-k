import Cert.DC08

/-! # Kernel checks of table C08: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC085 : rowsG tabC08 21198 40 10 = true := by decide +kernel
theorem rowsC086 : rowsG tabC08 21198 50 10 = true := by decide +kernel
theorem rowsC087 : rowsG tabC08 21198 60 10 = true := by decide +kernel
theorem rowsC088 : rowsG tabC08 21198 70 10 = true := by decide +kernel

end AK
