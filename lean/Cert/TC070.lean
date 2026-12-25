import AK.CertText
import Cert.DC07

/-! # The search of box C07: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC07 : SB := ⟨tabC07.g, tabC07.p₁, tabC07.p₂, tabC07.h, tabC07.W, 21198, 0⟩

def qC070 : PB := ⟨3, bs% "n n n n f 500 v 64523 n v 64410 v 65203 n n v 0 f 530 n f 503 v 64482 n n n v 0 f 207 n f 270 v 64482 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC071 : PB := ⟨3, bs% "n n n n f 500 v 65372 n v 0 f 530 n n v 65372 v 65498 n f 503 v 65372 n n n v 0 f 207 n v 0 v 0 n n f 270 v 65372 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC072 : PB := ⟨3, bs% "n n n n f 500 v 64584 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 64475 v 65280 n f 207 v 64584 n n f 270 v 64584 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC073 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65334 f 2", 1, [[1, 1]]⟩
def qC074 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65372 f 2", 1, [[1, 1]]⟩
def qC075 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65400 f 2", 1, [[1, 1]]⟩
def qC076 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC077 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64040 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC078 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64036 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC079 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64012 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0710 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 63982 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0711 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64018 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0712 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64038 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0713 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64040 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0714 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64036 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0715 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64041 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0716 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64016 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0717 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 63895 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0718 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 63967 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0719 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64020 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0720 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64038 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0721 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64040 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0722 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64038 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0723 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64016 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0724 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64036 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0725 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64038 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0726 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64040 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0727 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64034 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0728 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64038 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0729 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64040 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0730 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64036 n n v 0 v 64283 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0731 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 63987 n n v 0 v 64284 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0732 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64024 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0733 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 63958 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0734 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64026 n n v 0 v 64503 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0735 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64038 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0736 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64040 n n v 0 v 64584 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0737 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64040 n n v 0 v 64581 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0738 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64034 n n v 0 v 64477 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0739 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64040 n n v 0 v 64464 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0740 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64040 n n v 0 v 64473 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0741 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64040 n n v 0 v 64458 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0742 : PB := ⟨1, bs% "n n n f 5 v 64584 n v 0 v 64024 n n v 0 v 64256 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0743 : PB := ⟨1, bs% "n n n f 5 v 64584 n v 0 v 64030 n n v 0 v 64270 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0744 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64036 n n v 0 v 64280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0745 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64040 n n v 0 v 64279 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0746 : PB := ⟨1, bs% "n n n f 5 v 64584 n v 0 v 64040 n n v 0 v 64255 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0747 : PB := ⟨1, bs% "n n n f 5 v 64584 n v 0 v 64040 n n v 0 v 64254 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0748 : PB := ⟨1, bs% "n n n f 5 v 64584 n v 0 v 63958 n n v 0 v 64149 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0749 : PB := ⟨1, bs% "n n n f 5 v 64284 n v 0 v 63918 n n v 0 v 63918 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0750 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64584 f 530 n f 503 v 0 n n n v 64584 f 207 n f 270 v 0 n n v 65280 v 64584 n v 64584 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC070 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩
def nC071 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 934584883610⟩

end AK
