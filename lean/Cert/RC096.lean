import Cert.DC09

/-! # Kernel checks of table C09: rows from 200, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC0921 : rowsG tabC09 21569 200 10 = true := by decide +kernel
theorem rowsC0922 : rowsG tabC09 21569 210 10 = true := by decide +kernel
theorem rowsC0923 : rowsG tabC09 21569 220 10 = true := by decide +kernel
theorem rowsC0924 : rowsG tabC09 21569 230 1 = true := by decide +kernel

end AK
