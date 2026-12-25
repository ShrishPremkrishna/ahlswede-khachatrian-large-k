import Cert.DC13

/-! # Kernel checks of table C13: rows from 40, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC135 : rowsG tabC13 22424 40 10 = true := by decide +kernel
theorem rowsC136 : rowsG tabC13 22424 50 10 = true := by decide +kernel
theorem rowsC137 : rowsG tabC13 22424 60 10 = true := by decide +kernel
theorem rowsC138 : rowsG tabC13 22424 70 10 = true := by decide +kernel

end AK
