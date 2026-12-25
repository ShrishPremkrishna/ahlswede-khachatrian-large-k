import Cert.DC18

/-! # Kernel checks of table C18: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1817 : rowsG tabC18 21945 160 10 = true := by decide +kernel
theorem rowsC1818 : rowsG tabC18 21945 170 4 = true := by decide +kernel

end AK
