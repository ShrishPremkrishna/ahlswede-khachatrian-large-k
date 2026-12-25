import AK.DataC00

/-! # Kernel checks of table C00: rows from 0, 20 of them -/

namespace KSums

theorem rowsC001 : tabC00.rows 0 20 = true := by decide +kernel

end KSums
