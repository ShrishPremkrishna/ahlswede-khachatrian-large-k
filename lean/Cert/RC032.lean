import Cert.DC03

/-! # Kernel checks of table C03: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC035 : rowsG tabC03 18913 40 10 = true := by decide +kernel
theorem rowsC036 : rowsG tabC03 18913 50 9 = true := by decide +kernel

end AK
