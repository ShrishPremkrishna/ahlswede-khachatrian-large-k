import AK.DataC00

/-! # Kernel checks of table C00: rows from 100, 17 of them -/

namespace KSums

theorem rowsC006 : tabC00.rows 100 17 = true := by decide +kernel

end KSums
