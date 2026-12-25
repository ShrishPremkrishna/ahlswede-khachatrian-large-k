import Cert.DC01

/-! # Kernel checks of table C01: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC015 : rowsG tabC01 16990 40 10 = true := by decide +kernel
theorem rowsC016 : rowsG tabC01 16990 50 9 = true := by decide +kernel

end AK
