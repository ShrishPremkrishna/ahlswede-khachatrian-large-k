import AK.CertText
import Cert.DC24

/-! # The search of box C24: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC24 : SB := ⟨tabC24.g, tabC24.p₁, tabC24.p₂, tabC24.h, tabC24.W, 21292, 2⟩

def qC240 : PB := ⟨3, bs% "n n n n f 500 v 64323 n v 64288 v 65203 n n v 0 f 530 n f 503 v 64317 n n n v 0 f 207 n f 270 v 64317 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC241 : PB := ⟨3, bs% "n n n n f 500 v 65334 n v 0 f 530 n n v 65280 v 65485 n f 503 v 65334 n n n v 0 f 207 n v 0 v 0 n n f 270 v 65334 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC242 : PB := ⟨3, bs% "n n n n f 500 v 65372 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 65372 v 65498 n f 207 v 65372 n n f 270 v 65372 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC243 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC244 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64887 f 530 n n v 64887 f 503 n v 65372 v 64544 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64887 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC245 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64887 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64887 f 207 n v 65372 v 64544 n n f 270 v 0 n v 64887 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC246 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64372 f 530 n f 503 v 0 n n n v 64372 f 207 n f 270 v 0 n n v 65203 v 64318 n v 64347 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC240 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩
def nC241 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩
def nC243 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end AK
