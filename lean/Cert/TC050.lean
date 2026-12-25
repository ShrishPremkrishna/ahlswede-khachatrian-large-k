import AK.CertText
import Cert.DC05

/-! # The search of box C05: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC05 : SB := ⟨tabC05.g, tabC05.p₁, tabC05.p₂, tabC05.h, tabC05.W, 20276, 0⟩

def qC050 : PB := ⟨3, bs% "n n n n f 500 v 64594 n v 64594 v 65334 n n v 0 f 530 n f 503 v 64594 n n n v 0 f 207 n f 270 v 64594 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC051 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC052 : PB := ⟨3, bs% "n n n n f 500 v 64534 n v 0 f 530 n n v 64353 v 65203 n f 503 v 64462 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64462 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC053 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64887 v 65400 n f 207 v 64887 n n f 270 v 64887 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC054 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63889 n n v 0 v 64279 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC055 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63924 n n v 0 v 64270 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC056 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63930 n n v 0 v 64265 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC057 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63930 n n v 0 v 64270 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC058 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63930 n n v 0 v 64268 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC059 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63930 n n v 0 v 64281 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0510 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63930 n n v 0 v 64279 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0511 : PB := ⟨1, bs% "n n n f 5 v 64364 n v 0 v 63575 n n v 0 v 63953 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0512 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63945 n n v 0 v 64276 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0513 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63949 n n v 0 v 64223 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0514 : PB := ⟨1, bs% "n n n f 5 v 64594 n v 0 v 63901 n n v 0 v 64225 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0515 : PB := ⟨1, bs% "n n n f 5 v 64522 n v 0 v 63685 n n v 0 v 64111 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0516 : PB := ⟨1, bs% "n n n f 5 v 64321 n v 0 v 63791 n n v 0 v 63791 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0517 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64887 f 530 n f 503 v 0 n n n v 64887 f 207 n f 270 v 0 n n v 65372 v 64594 n v 64887 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC050 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 1099511627776⟩

end AK
