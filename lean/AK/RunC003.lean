import AK.DataC00

/-! # Kernel checks of table C00: rows from 40, 20 of them -/

namespace KSums

theorem rowsC003 : tabC00.rows 40 20 = true := by decide +kernel

end KSums
