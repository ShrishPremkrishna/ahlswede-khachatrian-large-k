import Cert.DC18

/-! # Kernel checks of table C18: rows from 120, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC1813 : rowsG tabC18 21945 120 10 = true := by decide +kernel
theorem rowsC1814 : rowsG tabC18 21945 130 10 = true := by decide +kernel
theorem rowsC1815 : rowsG tabC18 21945 140 10 = true := by decide +kernel
theorem rowsC1816 : rowsG tabC18 21945 150 10 = true := by decide +kernel

end AK
