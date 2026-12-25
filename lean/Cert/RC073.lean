import Cert.DC07

/-! # Kernel checks of table C07: rows from 80, written by `kernel/mklean.py` -/

namespace AK

open KSums

theorem rowsC079 : rowsG tabC07 20736 80 10 = true := by decide +kernel
theorem rowsC0710 : rowsG tabC07 20736 90 10 = true := by decide +kernel
theorem rowsC0711 : rowsG tabC07 20736 100 10 = true := by decide +kernel
theorem rowsC0712 : rowsG tabC07 20736 110 7 = true := by decide +kernel

end AK
