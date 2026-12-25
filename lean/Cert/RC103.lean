import Cert.DC10

/-! # Kernel checks of table C10: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC109 : rowsG tabC10 21942 80 10 = true := by decide +kernel
theorem rowsC1010 : rowsG tabC10 21942 90 10 = true := by decide +kernel
theorem rowsC1011 : rowsG tabC10 21942 100 10 = true := by decide +kernel
theorem rowsC1012 : rowsG tabC10 21942 110 10 = true := by decide +kernel

end AK
