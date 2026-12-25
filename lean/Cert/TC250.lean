import AK.CertText
import Cert.DC25

/-! # The search of box C25: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC25 : SB := ⟨tabC25.g, tabC25.p₁, tabC25.p₂, tabC25.h, tabC25.W, 20920, 2⟩

def qC250 : PB := ⟨3, bs% "n n n n f 500 v 64542 n v 64542 v 65334 n n v 0 f 530 n f 503 v 64542 n n n v 0 f 207 n f 270 v 64542 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC251 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC252 : PB := ⟨3, bs% "n n n n f 500 v 64542 n v 0 f 530 n n v 64542 v 65334 n f 503 v 64542 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64542 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC253 : PB := ⟨3, bs% "n n n n f 500 v 64542 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64522 v 65280 n f 207 v 64542 n n f 270 v 64542 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC254 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64887 f 530 n f 503 v 0 n n n v 64887 f 207 n f 270 v 0 n n v 65372 v 64542 n v 64887 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩

end AK
