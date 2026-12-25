import Cert.DC10

/-! # Kernel checks of table C10: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1017 : rowsG tabC10 21942 160 10 = true := by decide +kernel
theorem rowsC1018 : rowsG tabC10 21942 170 4 = true := by decide +kernel

end AK
