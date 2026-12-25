import AK.CertText
import Cert.DC01

/-! # The search of box C01: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC01 : SB := ⟨tabC01.g, tabC01.p₁, tabC01.p₂, tabC01.h, tabC01.W, 18018, 0⟩

def qC010 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩

end AK
