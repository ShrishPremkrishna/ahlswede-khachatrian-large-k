import Cert.DC29

/-! # Kernel checks of table C29: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC29 : Nat.ble (2 * tabC29.p₂) SS = true := by decide +kernel
theorem smallC29 : smallG tabC29 17720 = true := by decide +kernel
theorem bdcC29 : bdC29.check tabC29.g tabC29.p₁ tabC29.p₂ = true := by decide +kernel
theorem sinerrC29 : Nat.ble (bdC29.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC29.et = true := by decide +kernel
theorem lenC29 : Nat.ble tabC29.W.length (tabC29.K + 1) = true := by decide +kernel
theorem cantC29 : cantRow tabC29.g tabC29.p₂ (nth tabC29.b 0) = true := by decide +kernel
theorem posC29 : Nat.blt 0 (nthB (bdC29.f * tabC29.g.G) brC29 0).m = true := by decide +kernel
theorem fitsC29 : bdC29.fits tabC29.g brC29 59 10 tabC29.h tabC29.bi = true := by decide +kernel
theorem baserowsC29 : bdC29.rows tabC29.g tabC29.p₂ brC29 tabC29.b 0 10 = true := by decide +kernel

end AK
