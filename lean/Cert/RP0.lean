import Cert.DP

/-! # Kernel checks of table P: everything but the rows, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem halfP : Nat.ble (2 * tabP.p₂) SS = true := by decide +kernel
theorem smallP : smallG tabP 23068 = true := by decide +kernel
theorem bdcP : bdP.check tabP.g tabP.p₁ tabP.p₂ = true := by decide +kernel
theorem sinerrP : Nat.ble (bdP.M * (2 * 3 + 4 * (5 * DD / 10 ^ 12 + 1))) bdP.et = true := by decide +kernel
theorem lenP : Nat.ble tabP.W.length (tabP.K + 1) = true := by decide +kernel
theorem cantP : cantRow tabP.g tabP.p₂ (nth tabP.b 0) = true := by decide +kernel
theorem posP : Nat.blt 0 (nthB (bdP.f * tabP.g.G) brP 0).m = true := by decide +kernel
theorem fitsP : bdP.fits tabP.g brP 346 10 tabP.h tabP.bi = true := by decide +kernel
theorem baserowsP : bdP.rows tabP.g tabP.p₂ brP tabP.b 0 10 = true := by decide +kernel

end AK
