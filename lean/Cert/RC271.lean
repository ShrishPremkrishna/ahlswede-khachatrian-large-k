import Cert.DC27

/-! # Kernel checks of table C27: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC271 : rowsG tabC27 19110 0 10 = true := by decide +kernel
theorem rowsC272 : rowsG tabC27 19110 10 10 = true := by decide +kernel
theorem rowsC273 : rowsG tabC27 19110 20 10 = true := by decide +kernel
theorem rowsC274 : rowsG tabC27 19110 30 10 = true := by decide +kernel

end AK
