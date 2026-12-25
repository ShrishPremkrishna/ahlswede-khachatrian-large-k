import Cert.DC10

/-! # Kernel checks of table C10: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC105 : rowsG tabC10 21942 40 10 = true := by decide +kernel
theorem rowsC106 : rowsG tabC10 21942 50 10 = true := by decide +kernel
theorem rowsC107 : rowsG tabC10 21942 60 10 = true := by decide +kernel
theorem rowsC108 : rowsG tabC10 21942 70 10 = true := by decide +kernel

end AK
