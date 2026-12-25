import AK.CertText
import Cert.DC04

/-! # The search of box C04: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC04 : SB := ⟨tabC04.g, tabC04.p₁, tabC04.p₂, tabC04.h, tabC04.W, 19819, 0⟩

def qC040 : PB := ⟨3, bs% "n n n n f 500 v 64600 n v 64600 v 65334 n n v 0 f 530 n f 503 v 64600 n n n v 0 f 207 n f 270 v 64600 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC041 : PB := ⟨3, bs% "n n n n f 500 v 64600 n v 0 f 530 n n v 64600 v 65334 n f 503 v 64600 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64600 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC042 : PB := ⟨3, bs% "n n n n f 500 v 65334 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 65334 v 65490 n f 207 v 65334 n n f 270 v 65334 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC043 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC044 : PB := ⟨1, bs% "n n f 5 v 64600 n v 0 f 2", 1, [[1, 0]]⟩
def qC045 : PB := ⟨2, bs% "n n f 50 v 64600 n f 53 f 20", 1, [[1, 1], [0, 1]]⟩
def qC046 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64887 f 530 n n v 64887 f 503 n v 65372 v 64887 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64887 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC047 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 65334 f 530 n n v 0 v 0 n f 503 v 0 n n n v 65334 f 207 n v 65490 v 65280 n n f 270 v 0 n v 65334 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC048 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 0 v 0 n n v 65334 f 53 n v 0 v 0 n n n v 65280 v 0 n f 27 v 0 n n v 65485 v 65280 n v 65280 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC049 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65334 f 530 n f 503 v 0 n n n v 65280 v 0 n f 270 v 0 n n v 65485 v 65280 n v 65280 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC0410 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65334 f 530 n f 503 v 0 n n n v 65334 f 207 n f 270 v 0 n n v 65490 v 65280 n v 65334 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC040 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩
def nC041 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 934584883610⟩
def nC043 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end AK
