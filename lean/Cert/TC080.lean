import AK.CertText
import Cert.DC08

/-! # The search of box C08: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC08 : SB := ⟨tabC08.g, tabC08.p₁, tabC08.p₂, tabC08.h, tabC08.W, 21569, 0⟩

def qC080 : PB := ⟨2, bs% "n n n n f 50 v 65084 n v 65084 v 65452 n n v 0 f 53 n v 0 v 65084 n n n v 0 v 24383 n f 27 v 65203 n n v 0 v 0 n v 0 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC081 : PB := ⟨3, bs% "n n n n f 500 v 65084 n v 65084 v 65452 n n v 0 f 530 n f 503 v 65084 n n n v 0 v 24383 n f 270 v 65203 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC082 : PB := ⟨3, bs% "n n n n f 500 v 65203 n v 65084 v 65452 n n v 0 f 530 n f 503 v 65084 n n n v 0 f 207 n f 270 v 65084 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC083 : PB := ⟨2, bs% "n n n n f 50 v 65203 n v 0 f 53 n n v 65203 v 65463 n v 0 v 65203 n n n v 0 v 24033 n v 0 v 0 n n f 27 v 65280 n v 0 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC084 : PB := ⟨3, bs% "n n n n f 500 v 65203 n v 0 f 530 n n v 65203 v 65463 n f 503 v 65203 n n n v 0 v 24033 n v 0 v 0 n n f 270 v 65280 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC085 : PB := ⟨3, bs% "n n n n f 500 v 65203 n v 0 f 530 n n v 65203 v 65463 n f 503 v 65203 n n n v 0 f 207 n v 0 v 0 n n f 270 v 65203 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC086 : PB := ⟨3, bs% "n n n n f 500 v 65203 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 65203 v 65463 n f 207 v 65203 n n f 270 v 65203 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC087 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65334 f 2", 1, [[1, 1]]⟩
def qC088 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65372 f 2", 1, [[1, 1]]⟩
def qC089 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65400 f 2", 1, [[1, 1]]⟩
def qC0810 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC0811 : PB := ⟨1, bs% "n n n f 5 v 65439 n v 0 v 64189 n n v 0 v 65400 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0812 : PB := ⟨1, bs% "n n n f 5 v 65472 n v 0 v 64188 n n v 0 v 65452 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0813 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64193 n n v 0 v 65439 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0814 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64190 n n v 0 v 65439 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0815 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64184 n n v 0 v 65439 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0816 : PB := ⟨1, bs% "n n n f 5 v 65472 n v 0 v 64187 n n v 0 v 65439 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0817 : PB := ⟨1, bs% "n n n f 5 v 65472 n v 0 v 64189 n n v 0 v 65452 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0818 : PB := ⟨1, bs% "n n n f 5 v 65439 n v 0 v 64171 n n v 0 v 65400 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0819 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64192 n n v 0 v 65422 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0820 : PB := ⟨1, bs% "n n n f 5 v 65439 n v 0 v 64155 n n v 0 v 65400 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0821 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64182 n n v 0 v 65422 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0822 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64189 n n v 0 v 65422 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0823 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64188 n n v 0 v 65422 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0824 : PB := ⟨1, bs% "n n n f 5 v 65463 n v 0 v 64188 n n v 0 v 65439 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0825 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64190 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0826 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64180 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0827 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64152 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0828 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64192 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0829 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64188 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0830 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64151 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0831 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64184 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0832 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64189 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0833 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64190 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0834 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64192 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0835 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64184 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0836 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64177 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0837 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64188 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0838 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64189 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0839 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64182 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0840 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64189 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0841 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64180 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0842 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64187 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0843 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64189 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0844 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64189 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0845 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64188 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0846 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64189 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0847 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 64190 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0848 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64050 n n v 0 v 64286 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0849 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64041 n n v 0 v 64287 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0850 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 63993 n n v 0 v 64288 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0851 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64028 n n v 0 v 64581 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0852 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 63964 n n v 0 v 64581 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0853 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64031 n n v 0 v 64499 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0854 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64041 n n v 0 v 64581 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0855 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64045 n n v 0 v 64581 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0856 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64043 n n v 0 v 64581 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0857 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64043 n n v 0 v 64577 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0858 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64039 n n v 0 v 64447 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0859 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64043 n n v 0 v 64490 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0860 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64043 n n v 0 v 64484 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0861 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64043 n n v 0 v 64499 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0862 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64028 n n v 0 v 64259 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0863 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64033 n n v 0 v 64272 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0864 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64041 n n v 0 v 64283 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0865 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64045 n n v 0 v 64283 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0866 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64043 n n v 0 v 64258 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0867 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64045 n n v 0 v 64256 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0868 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64043 n n v 0 v 64259 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0869 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64051 n n v 0 v 64194 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0870 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64028 n n v 0 v 64168 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0871 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 63949 n n v 0 v 64173 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0872 : PB := ⟨1, bs% "n n n f 5 v 64473 n v 0 v 64013 n n v 0 v 64119 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0873 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64038 n n v 0 v 64158 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0874 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64043 n n v 0 v 64167 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0875 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64045 n n v 0 v 64166 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0876 : PB := ⟨1, bs% "n n n f 5 v 64581 n v 0 v 64045 n n v 0 v 64169 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0877 : PB := ⟨1, bs% "n n n f 5 v 64288 n v 0 v 63929 n n v 0 v 63929 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC0878 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 64581 f 530 n f 503 v 0 n n n v 64581 f 207 n f 270 v 0 n n v 65280 v 64581 n v 64581 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC080 : Nd := ⟨[⟨false, 1077521395220, 1099511627776⟩, ⟨true, 1077521395220, 1099511627776⟩, ⟨true, 1077521395220, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 2180963777065, 2249118895098, 1099511627776⟩
def nC081 : Nd := ⟨[⟨true, 824633720832, 1099511627776⟩, ⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18378336858276, 1011550697554⟩
def nC082 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨false, 824633720832, 1099511627776⟩, ⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 4439965391913, 1099511627776⟩
def nC083 : Nd := ⟨[⟨false, 824633720832, 1099511627776⟩, ⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18378336858276, 1099511627776⟩
def nC084 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨false, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 8704008923382, 1099511627776⟩
def nC085 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1099511627776⟩
def nC086 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 934584883610⟩
def nC088 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1099511627776⟩

end AK
