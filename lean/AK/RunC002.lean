import AK.DataC00

/-! # Kernel checks of table C00: rows from 20, 20 of them -/

namespace KSums

theorem rowsC002 : tabC00.rows 20 20 = true := by decide +kernel

end KSums
