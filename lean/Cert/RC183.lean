import Cert.DC18

/-! # Kernel checks of table C18: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC189 : rowsG tabC18 21945 80 10 = true := by decide +kernel
theorem rowsC1810 : rowsG tabC18 21945 90 10 = true := by decide +kernel
theorem rowsC1811 : rowsG tabC18 21945 100 10 = true := by decide +kernel
theorem rowsC1812 : rowsG tabC18 21945 110 10 = true := by decide +kernel

end AK
