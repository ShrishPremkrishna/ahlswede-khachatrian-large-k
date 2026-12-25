import AK.CertText
import Cert.DC26

/-! # The search of box C26: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC26 : SB := ⟨tabC26.g, tabC26.p₁, tabC26.p₂, tabC26.h, tabC26.W, 20552, 2⟩

def qC260 : PB := ⟨3, bs% "n n n n f 500 v 64425 n v 64304 v 65203 n n v 0 f 530 n f 503 v 64397 n n n v 0 f 207 n f 270 v 64397 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC261 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC262 : PB := ⟨3, bs% "n n n n f 500 v 64425 n v 0 f 530 n n v 64304 v 65203 n f 503 v 64397 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64397 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC263 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64537 v 65400 n f 207 v 64887 n n f 270 v 64887 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC264 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64537 f 530 n f 503 v 0 n n n v 64537 f 207 n f 270 v 0 n n v 65280 v 64537 n v 64537 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC260 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end AK
