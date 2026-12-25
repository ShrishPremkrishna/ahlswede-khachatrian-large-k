import AK.DataS00

/-! # Kernel checks of table S00: rows from 40, 19 of them -/

namespace KSums

theorem rowsS003 : tabS00.rows 40 19 = true := by decide +kernel

end KSums
