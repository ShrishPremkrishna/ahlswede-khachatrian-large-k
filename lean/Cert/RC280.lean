import Cert.DC28

/-! # Kernel checks of table C28: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC28 : Nat.ble (2 * tabC28.p₂) SS = true := by decide +kernel
theorem smallC28 : smallG tabC28 18409 = true := by decide +kernel
theorem bdcC28 : bdC28.check tabC28.g tabC28.p₁ tabC28.p₂ = true := by decide +kernel
theorem sinerrC28 : Nat.ble (bdC28.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC28.et = true := by decide +kernel
theorem lenC28 : Nat.ble tabC28.W.length (tabC28.K + 1) = true := by decide +kernel
theorem cantC28 : cantRow tabC28.g tabC28.p₂ (nth tabC28.b 0) = true := by decide +kernel
theorem posC28 : Nat.blt 0 (nthB (bdC28.f * tabC28.g.G) brC28 0).m = true := by decide +kernel
theorem fitsC28 : bdC28.fits tabC28.g brC28 59 10 tabC28.h tabC28.bi = true := by decide +kernel
theorem baserowsC28 : bdC28.rows tabC28.g tabC28.p₂ brC28 tabC28.b 0 10 = true := by decide +kernel

end AK
