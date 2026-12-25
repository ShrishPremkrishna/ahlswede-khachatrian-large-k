import Cert.DC09

/-! # Kernel checks of table C09: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC0917 : rowsG tabC09 21569 160 10 = true := by decide +kernel
theorem rowsC0918 : rowsG tabC09 21569 170 10 = true := by decide +kernel
theorem rowsC0919 : rowsG tabC09 21569 180 10 = true := by decide +kernel
theorem rowsC0920 : rowsG tabC09 21569 190 10 = true := by decide +kernel

end AK
