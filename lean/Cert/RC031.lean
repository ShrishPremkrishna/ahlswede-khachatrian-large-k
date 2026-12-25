import Cert.DC03

/-! # Kernel checks of table C03: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC031 : rowsG tabC03 18913 0 10 = true := by decide +kernel
theorem rowsC032 : rowsG tabC03 18913 10 10 = true := by decide +kernel
theorem rowsC033 : rowsG tabC03 18913 20 10 = true := by decide +kernel
theorem rowsC034 : rowsG tabC03 18913 30 10 = true := by decide +kernel

end AK
