import Cert.DC09

/-! # Kernel checks of table C09: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC091 : rowsG tabC09 21569 0 10 = true := by decide +kernel
theorem rowsC092 : rowsG tabC09 21569 10 10 = true := by decide +kernel
theorem rowsC093 : rowsG tabC09 21569 20 10 = true := by decide +kernel
theorem rowsC094 : rowsG tabC09 21569 30 10 = true := by decide +kernel

end AK
