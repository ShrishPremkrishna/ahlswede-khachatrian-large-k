import Cert.DC09

/-! # Kernel checks of table C09: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC095 : rowsG tabC09 21569 40 10 = true := by decide +kernel
theorem rowsC096 : rowsG tabC09 21569 50 10 = true := by decide +kernel
theorem rowsC097 : rowsG tabC09 21569 60 10 = true := by decide +kernel
theorem rowsC098 : rowsG tabC09 21569 70 10 = true := by decide +kernel

end AK
