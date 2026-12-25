import Cert.DC10

/-! # Kernel checks of table C10: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC101 : rowsG tabC10 21942 0 10 = true := by decide +kernel
theorem rowsC102 : rowsG tabC10 21942 10 10 = true := by decide +kernel
theorem rowsC103 : rowsG tabC10 21942 20 10 = true := by decide +kernel
theorem rowsC104 : rowsG tabC10 21942 30 10 = true := by decide +kernel

end AK
