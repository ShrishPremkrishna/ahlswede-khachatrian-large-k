import AK.CertText
import Cert.DC02

/-! # The search of box C02: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC02 : SB := ⟨tabC02.g, tabC02.p₁, tabC02.p₂, tabC02.h, tabC02.W, 18913, 0⟩

def qC020 : PB := ⟨3, bs% "n n n n f 500 v 64503 n v 64384 v 65203 n n v 0 f 530 n f 503 v 64450 n n n v 0 f 207 n f 270 v 64450 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC021 : PB := ⟨3, bs% "n n n n f 500 v 64515 n v 0 f 530 n n v 64394 v 65203 n f 503 v 64464 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64464 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC022 : PB := ⟨3, bs% "n n n n f 500 v 64515 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64394 v 65203 n f 207 v 64464 n n f 270 v 64464 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC023 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC024 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64472 f 530 n n v 64472 f 503 n v 65203 v 64343 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64413 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def nC020 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩

end AK
