import AK.CertText
import Cert.DC27

/-! # The search of box C27: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC27 : SB := ⟨tabC27.g, tabC27.p₁, tabC27.p₂, tabC27.h, tabC27.W, 19824, 2⟩

def qC270 : PB := ⟨3, bs% "n n n n f 500 v 64297 n v 64288 v 65084 n n v 0 f 530 n f 503 v 64296 n n n v 0 f 207 n f 270 v 64303 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC271 : PB := ⟨3, bs% "n n n n f 500 v 64302 n v 0 f 530 n n v 64292 v 65084 n f 503 v 64300 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64308 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC272 : PB := ⟨3, bs% "n n n n f 500 v 64534 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64534 v 65334 n f 207 v 64534 n n f 270 v 64534 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC273 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC274 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64534 f 530 n n v 64534 f 503 n v 65334 v 64534 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64534 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC275 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64534 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64534 f 207 n v 65280 v 64534 n n f 270 v 0 n v 64534 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC276 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64534 f 530 n f 503 v 0 n n n v 64534 f 207 n f 270 v 0 n n v 65280 v 64534 n v 64534 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩

end AK
