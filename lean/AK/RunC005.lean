import AK.DataC00

/-! # Kernel checks of table C00: rows from 80, 20 of them -/

namespace KSums

theorem rowsC005 : tabC00.rows 80 20 = true := by decide +kernel

end KSums
