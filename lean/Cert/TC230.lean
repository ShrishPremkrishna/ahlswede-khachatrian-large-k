import AK.CertText
import Cert.DC23

/-! # The search of box C23: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC23 : SB := ⟨tabC23.g, tabC23.p₁, tabC23.p₂, tabC23.h, tabC23.W, 21667, 2⟩

def qC230 : PB := ⟨3, bs% "n n n n f 500 v 65372 n v 65334 v 65498 n n v 0 f 530 n f 503 v 65400 n n n v 0 f 207 n f 270 v 65400 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC231 : PB := ⟨3, bs% "n n n n f 500 v 65400 n v 65372 v 65502 n n v 0 f 530 n f 503 v 65400 n n n v 0 f 207 n f 270 v 65400 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC232 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC233 : PB := ⟨2, bs% "n n n n f 50 v 64265 n v 0 f 53 n n v 64224 v 65084 n v 0 v 64226 n n n v 0 v 27569 n v 0 v 0 n n f 27 v 64279 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC234 : PB := ⟨2, bs% "n n n n f 50 v 64547 n v 0 f 53 n n v 64547 v 65334 n v 0 v 64547 n n n v 0 v 27432 n v 0 v 0 n n f 27 v 64887 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC235 : PB := ⟨3, bs% "n n n n f 500 v 64279 n v 0 f 530 n n v 64255 v 65203 n f 503 v 64273 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64273 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC236 : PB := ⟨2, bs% "n n n n f 50 v 64887 n v 0 f 53 n n v 0 v 27432 n v 0 v 0 n n n v 64547 v 65372 n v 0 v 64547 n n f 27 v 64887 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC237 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64547 v 65400 n f 207 v 64887 n n f 270 v 64887 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC238 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64547 f 530 n n v 64547 f 503 n v 65280 v 64520 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 64547 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC239 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 64547 f 530 n n v 0 v 0 n f 503 v 0 n n n v 64547 f 207 n v 65280 v 64504 n n f 270 v 0 n v 64547 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC2310 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 0 v 0 n n v 65372 f 53 n v 0 v 0 n n n v 65372 v 0 n f 27 v 0 n n v 65495 v 65334 n v 65334 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC2311 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65372 f 530 n f 503 v 0 n n n v 65372 v 0 n f 270 v 0 n n v 65495 v 65334 n v 65334 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC2312 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65372 f 530 n f 503 v 0 n n n v 65372 f 207 n f 270 v 0 n n v 65498 v 65372 n v 65372 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC230 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1099511627776⟩
def nC231 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 1187300759306, 2374601518612, 1099511627776⟩
def nC233 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩

end AK
