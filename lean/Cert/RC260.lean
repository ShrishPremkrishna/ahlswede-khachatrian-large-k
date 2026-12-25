import Cert.DC26

/-! # Kernel checks of table C26: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC26 : Nat.ble (2 * tabC26.p₂) SS = true := by decide +kernel
theorem smallC26 : smallG tabC26 19824 = true := by decide +kernel
theorem bdcC26 : bdC26.check tabC26.g tabC26.p₁ tabC26.p₂ = true := by decide +kernel
theorem sinerrC26 : Nat.ble (bdC26.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC26.et = true := by decide +kernel
theorem lenC26 : Nat.ble tabC26.W.length (tabC26.K + 1) = true := by decide +kernel
theorem cantC26 : cantRow tabC26.g tabC26.p₂ (nth tabC26.b 0) = true := by decide +kernel
theorem posC26 : Nat.blt 0 (nthB (bdC26.f * tabC26.g.G) brC26 0).m = true := by decide +kernel
theorem fitsC26 : bdC26.fits tabC26.g brC26 117 10 tabC26.h tabC26.bi = true := by decide +kernel
theorem baserowsC26 : bdC26.rows tabC26.g tabC26.p₂ brC26 tabC26.b 0 10 = true := by decide +kernel

end AK
