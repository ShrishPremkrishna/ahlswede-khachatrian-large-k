import Cert.TC280

/-! # The search tree of box C28, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def tC280 : Tr := srch% scC28 (root true 36) "trttttt0mmm0t0mmt0mmmmttm0mm0tmtmmtm0mmttt0m0mtmmm0tm0mmmt0mt0mmm0m0mmtttt0mmmmmmtttttmmtmtm0m0tmmmtmtmmttt0mmmmt0mmmttttmmmmmtttttmtmmtmmttttrtmmttmmmmmmmtmtmtrmmmtmmtttmmtmmmmm"
theorem cC280 : scC28.run [] [] tC280 (root true 36) = true := by decide +kernel

noncomputable def tC281 : Tr := srch% scC28 (root false 36) "trtttttmmmtmmtttmmmt0mmmttttmmmmmtttttzmmttmmtmmtttmm0mmt0mmmtttt0mmmmmmtttttmttmttrmmmmmmtmtmmttttrmmmmmmtmtmmtttmmtmmmmm"
theorem cC281 : scC28.run [] [] tC281 (root false 36) = true := by decide +kernel

end AK
