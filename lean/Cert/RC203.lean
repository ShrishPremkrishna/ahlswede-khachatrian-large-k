import Cert.DC20

/-! # Kernel checks of table C20: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC209 : rowsG tabC20 22274 80 10 = true := by decide +kernel
theorem rowsC2010 : rowsG tabC20 22274 90 10 = true := by decide +kernel
theorem rowsC2011 : rowsG tabC20 22274 100 10 = true := by decide +kernel
theorem rowsC2012 : rowsG tabC20 22274 110 10 = true := by decide +kernel

end AK
