import Cert.DC02

/-! # Kernel checks of table C02: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC02 : Nat.ble (2 * tabC02.p₂) SS = true := by decide +kernel
theorem smallC02 : smallG tabC02 18018 = true := by decide +kernel
theorem bdcC02 : bdC02.check tabC02.g tabC02.p₁ tabC02.p₂ = true := by decide +kernel
theorem sinerrC02 : Nat.ble (bdC02.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC02.et = true := by decide +kernel
theorem lenC02 : Nat.ble tabC02.W.length (tabC02.K + 1) = true := by decide +kernel
theorem cantC02 : cantRow tabC02.g tabC02.p₂ (nth tabC02.b 0) = true := by decide +kernel
theorem posC02 : Nat.blt 0 (nthB (bdC02.f * tabC02.g.G) brC02 0).m = true := by decide +kernel
theorem fitsC02 : bdC02.fits tabC02.g brC02 59 10 tabC02.h tabC02.bi = true := by decide +kernel
theorem baserowsC02 : bdC02.rows tabC02.g tabC02.p₂ brC02 tabC02.b 0 10 = true := by decide +kernel

end AK
