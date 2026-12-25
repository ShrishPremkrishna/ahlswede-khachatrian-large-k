import AK.DataS00

/-! # Kernel checks of table S00: rows from 20, 20 of them -/

namespace KSums

theorem rowsS002 : tabS00.rows 20 20 = true := by decide +kernel

end KSums
