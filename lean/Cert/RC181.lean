import Cert.DC18

/-! # Kernel checks of table C18: rows from 0, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC181 : rowsG tabC18 21945 0 10 = true := by decide +kernel
theorem rowsC182 : rowsG tabC18 21945 10 10 = true := by decide +kernel
theorem rowsC183 : rowsG tabC18 21945 20 10 = true := by decide +kernel
theorem rowsC184 : rowsG tabC18 21945 30 10 = true := by decide +kernel

end AK
