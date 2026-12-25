import Cert.DC07

/-! # Kernel checks of table C07: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC071 : rowsG tabC07 20736 0 10 = true := by decide +kernel
theorem rowsC072 : rowsG tabC07 20736 10 10 = true := by decide +kernel
theorem rowsC073 : rowsG tabC07 20736 20 10 = true := by decide +kernel
theorem rowsC074 : rowsG tabC07 20736 30 10 = true := by decide +kernel

end AK
