import Cert.DC20

/-! # Kernel checks of table C20: rows from 160, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC2017 : rowsG tabC20 22274 160 10 = true := by decide +kernel
theorem rowsC2018 : rowsG tabC20 22274 170 4 = true := by decide +kernel

end AK
