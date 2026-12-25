import AK.DataC00

/-! # Kernel checks of table C00: everything but the rows of the table -/

namespace KSums

set_option maxRecDepth 100000

theorem halfC00 : Nat.ble (2 * tabC00.p₂) SS = true := by decide +kernel
theorem smallC00 : tabC00.small = true := by decide +kernel
theorem bdcheckC00 : bdC00.check tabC00.g tabC00.p₁ tabC00.p₂ = true := by decide +kernel
theorem sinerrC00 : Nat.ble (bdC00.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC00.et = true := by decide +kernel
theorem lenC00 : Nat.ble tabC00.W.length (tabC00.K + 1) = true := by decide +kernel
theorem cantC00 : cantRow tabC00.g tabC00.p₂ (nth tabC00.b 0) = true := by decide +kernel
theorem posC00 : Nat.blt 0 (nthB (bdC00.f * tabC00.g.G) brC00 0).m = true := by decide +kernel
theorem fitsC00 : bdC00.fits tabC00.g brC00 117 10 tabC00.h tabC00.bi = true := by decide +kernel
theorem baserowsC00 : bdC00.rows tabC00.g tabC00.p₂ brC00 tabC00.b 0 10 = true := by decide +kernel

end KSums
