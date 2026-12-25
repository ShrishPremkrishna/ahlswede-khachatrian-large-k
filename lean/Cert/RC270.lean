import Cert.DC27

/-! # Kernel checks of table C27: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfC27 : Nat.ble (2 * tabC27.p₂) SS = true := by decide +kernel
theorem smallC27 : smallG tabC27 19110 = true := by decide +kernel
theorem bdcC27 : bdC27.check tabC27.g tabC27.p₁ tabC27.p₂ = true := by decide +kernel
theorem sinerrC27 : Nat.ble (bdC27.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdC27.et = true := by decide +kernel
theorem lenC27 : Nat.ble tabC27.W.length (tabC27.K + 1) = true := by decide +kernel
theorem cantC27 : cantRow tabC27.g tabC27.p₂ (nth tabC27.b 0) = true := by decide +kernel
theorem posC27 : Nat.blt 0 (nthB (bdC27.f * tabC27.g.G) brC27 0).m = true := by decide +kernel
theorem fitsC27 : bdC27.fits tabC27.g brC27 59 10 tabC27.h tabC27.bi = true := by decide +kernel
theorem baserowsC27 : bdC27.rows tabC27.g tabC27.p₂ brC27 tabC27.b 0 10 = true := by decide +kernel

end AK
