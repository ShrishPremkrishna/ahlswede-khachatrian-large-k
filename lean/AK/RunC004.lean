import AK.DataC00

/-! # Kernel checks of table C00: rows from 60, 20 of them -/

namespace KSums

theorem rowsC004 : tabC00.rows 60 20 = true := by decide +kernel

end KSums
