import AK.DataS00

/-! # Kernel checks of table S00: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfS00 : Nat.ble (2 * tabS00.p₂) SS = true := by decide +kernel
theorem smallS00 : tabS00.small = true := by decide +kernel
theorem bdcheckS00 : bdS00.check tabS00.g tabS00.p₁ tabS00.p₂ = true := by decide +kernel
theorem sinerrS00 : Nat.ble (bdS00.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdS00.et = true := by decide +kernel
theorem lenS00 : Nat.ble tabS00.W.length (tabS00.K + 1) = true := by decide +kernel
theorem cantS00 : cantRow tabS00.g tabS00.p₂ (nth tabS00.b 0) = true := by decide +kernel
theorem posS00 : Nat.blt 0 (nthB (bdS00.f * tabS00.g.G) brS00 0).m = true := by decide +kernel
theorem fitsS00 : bdS00.fits tabS00.g brS00 59 10 tabS00.h tabS00.bi = true := by decide +kernel
theorem baserowsS00 : bdS00.rows tabS00.g tabS00.p₂ brS00 tabS00.b 0 10 = true := by decide +kernel

end KSums
