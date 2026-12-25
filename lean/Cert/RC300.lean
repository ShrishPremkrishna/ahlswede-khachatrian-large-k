import Cert.DC30

/-! # Kernel checks of table C30: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC30 : Nat.ble (2 * tabC30.p₂) SS = true := by decide +kernel
theorem smallC30 : smallG tabC30 16384 = true := by decide +kernel
theorem bdcC30 : bdC30.check tabC30.g tabC30.p₁ tabC30.p₂ = true := by decide +kernel
theorem sinerrC30 : Nat.ble (bdC30.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC30.et = true := by decide +kernel
theorem lenC30 : Nat.ble tabC30.W.length (tabC30.K + 1) = true := by decide +kernel
theorem cantC30 : cantRow tabC30.g tabC30.p₂ (nth tabC30.b 0) = true := by decide +kernel
theorem posC30 : Nat.blt 0 (nthB (bdC30.f * tabC30.g.G) brC30 0).m = true := by decide +kernel
theorem fitsC30 : bdC30.fits tabC30.g brC30 59 10 tabC30.h tabC30.bi = true := by decide +kernel
theorem baserowsC30 : bdC30.rows tabC30.g tabC30.p₂ brC30 tabC30.b 0 10 = true := by decide +kernel

end AK
