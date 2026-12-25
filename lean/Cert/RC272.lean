import Cert.DC27

/-! # Kernel checks of table C27: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC275 : rowsG tabC27 19110 40 10 = true := by decide +kernel
theorem rowsC276 : rowsG tabC27 19110 50 9 = true := by decide +kernel

end AK
