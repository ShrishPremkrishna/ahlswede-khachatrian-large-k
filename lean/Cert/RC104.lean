import Cert.DC10

/-! # Kernel checks of table C10: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1013 : rowsG tabC10 21942 120 10 = true := by decide +kernel
theorem rowsC1014 : rowsG tabC10 21942 130 10 = true := by decide +kernel
theorem rowsC1015 : rowsG tabC10 21942 140 10 = true := by decide +kernel
theorem rowsC1016 : rowsG tabC10 21942 150 10 = true := by decide +kernel

end AK
