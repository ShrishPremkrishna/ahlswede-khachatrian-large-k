import Cert.DC09

/-! # Kernel checks of table C09: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC0913 : rowsG tabC09 21569 120 10 = true := by decide +kernel
theorem rowsC0914 : rowsG tabC09 21569 130 10 = true := by decide +kernel
theorem rowsC0915 : rowsG tabC09 21569 140 10 = true := by decide +kernel
theorem rowsC0916 : rowsG tabC09 21569 150 10 = true := by decide +kernel

end AK
