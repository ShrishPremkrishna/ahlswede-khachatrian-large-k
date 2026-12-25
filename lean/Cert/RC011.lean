import Cert.DC01

/-! # Kernel checks of table C01: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC011 : rowsG tabC01 16990 0 10 = true := by decide +kernel
theorem rowsC012 : rowsG tabC01 16990 10 10 = true := by decide +kernel
theorem rowsC013 : rowsG tabC01 16990 20 10 = true := by decide +kernel
theorem rowsC014 : rowsG tabC01 16990 30 10 = true := by decide +kernel

end AK
