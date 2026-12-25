import Cert.DC09

/-! # Kernel checks of table C09: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC099 : rowsG tabC09 21569 80 10 = true := by decide +kernel
theorem rowsC0910 : rowsG tabC09 21569 90 10 = true := by decide +kernel
theorem rowsC0911 : rowsG tabC09 21569 100 10 = true := by decide +kernel
theorem rowsC0912 : rowsG tabC09 21569 110 10 = true := by decide +kernel

end AK
