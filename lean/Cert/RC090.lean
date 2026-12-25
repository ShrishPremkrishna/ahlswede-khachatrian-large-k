import Cert.DC09

/-! # Kernel checks of table C09: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC09 : Nat.ble (2 * tabC09.p₂) SS = true := by decide +kernel
theorem smallC09 : smallG tabC09 21569 = true := by decide +kernel
theorem bdcC09 : bdC09.check tabC09.g tabC09.p₁ tabC09.p₂ = true := by decide +kernel
theorem sinerrC09 : Nat.ble (bdC09.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC09.et = true := by decide +kernel
theorem lenC09 : Nat.ble tabC09.W.length (tabC09.K + 1) = true := by decide +kernel
theorem cantC09 : cantRow tabC09.g tabC09.p₂ (nth tabC09.b 0) = true := by decide +kernel
theorem posC09 : Nat.blt 0 (nthB (bdC09.f * tabC09.g.G) brC09 0).m = true := by decide +kernel
theorem fitsC09 : bdC09.fits tabC09.g brC09 231 10 tabC09.h tabC09.bi = true := by decide +kernel
theorem baserowsC09 : bdC09.rows tabC09.g tabC09.p₂ brC09 tabC09.b 0 10 = true := by decide +kernel

end AK
