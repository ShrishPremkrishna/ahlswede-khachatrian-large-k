import AK.CertText
import Cert.DC16

/-! # The search of box C16: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC16 : SB := ⟨tabC16.g, tabC16.p₁, tabC16.p₂, tabC16.h, tabC16.W, 21372, 2⟩

def qC160 : PB := ⟨3, bs% "n n n n f 500 v 64531 n v 64422 v 65203 n n v 0 f 530 n f 503 v 64496 n n n v 0 f 207 n f 270 v 64496 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC161 : PB := ⟨3, bs% "n n n n f 500 v 65334 n v 0 f 530 n n v 65334 v 65490 n f 503 v 65334 n n n v 0 f 207 n v 0 v 0 n n f 270 v 65334 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC162 : PB := ⟨2, bs% "n n n n f 50 v 65203 n v 0 f 53 n n v 0 v 25825 n v 0 v 0 n n n v 65084 v 65463 n v 0 v 65203 n n f 27 v 65203 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC163 : PB := ⟨3, bs% "n n n n f 500 v 65203 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 65203 v 65463 n f 207 v 65203 n n f 270 v 65203 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC164 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC165 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 65400 f 53 n n v 65372 v 0 n v 65498 v 65334 n n n v 0 v 0 n v 25825 v 0 n n f 27 v 0 n v 65400 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC166 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 65400 f 530 n n v 65400 f 503 n v 65502 v 65372 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 65400 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC167 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64887 f 53 n n v 0 v 0 n v 25646 v 0 n n n v 64887 v 0 n v 65400 v 64563 n n f 27 v 0 n v 64887 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC168 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64887 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64887 f 207 n v 65422 v 64887 n n f 270 v 0 n v 64887 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC169 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65280 f 530 n f 503 v 0 n n n v 65280 f 207 n f 270 v 0 n n v 65485 v 65280 n v 65280 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC160 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩
def nC162 : Nd := ⟨[⟨false, 1099511627776, 1099511627776⟩], 0, 9895604649984, 1099511627776⟩

end AK
