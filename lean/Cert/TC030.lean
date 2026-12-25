import AK.CertText
import Cert.DC03

/-! # The search of box C03: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC03 : SB := ⟨tabC03.g, tabC03.p₁, tabC03.p₂, tabC03.h, tabC03.W, 19365, 0⟩

def qC030 : PB := ⟨3, bs% "n n n n f 500 v 64356 n v 64350 v 65203 n n v 0 f 530 n f 503 v 64353 n n n v 0 f 207 n f 270 v 64362 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC031 : PB := ⟨3, bs% "n n n n f 500 v 64341 n v 64337 v 65084 n n v 0 f 530 n f 503 v 64339 n n n v 0 f 207 n f 270 v 64351 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC032 : PB := ⟨3, bs% "n n n n f 500 v 64352 n v 0 f 530 n n v 64346 v 65084 n f 503 v 64349 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64358 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC033 : PB := ⟨3, bs% "n n n n f 500 v 64411 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64344 v 65203 n f 207 v 64347 n n f 270 v 64347 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC034 : PB := ⟨3, bs% "n n n n f 500 v 64605 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64605 v 65280 n f 207 v 64605 n n f 270 v 64605 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC035 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC036 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64605 f 530 n f 503 v 0 n n n v 64605 f 207 n f 270 v 0 n n v 65280 v 64605 n v 64605 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩

end AK
