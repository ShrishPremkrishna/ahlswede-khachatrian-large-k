import Cert.DC20

/-! # Kernel checks of table C20: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC2013 : rowsG tabC20 22274 120 10 = true := by decide +kernel
theorem rowsC2014 : rowsG tabC20 22274 130 10 = true := by decide +kernel
theorem rowsC2015 : rowsG tabC20 22274 140 10 = true := by decide +kernel
theorem rowsC2016 : rowsG tabC20 22274 150 10 = true := by decide +kernel

end AK
