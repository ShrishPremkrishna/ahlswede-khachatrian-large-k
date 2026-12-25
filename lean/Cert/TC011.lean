import Cert.TC010

/-! # The search tree of box C01, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC010 : Tr := tieT% scC01 1 0 "AmAAAAmAmmmmm"
noncomputable def fC010a : Tr × Tr := (tieT% scC01 1 1 "m", tieT% scC01 1 2 "m")
theorem rC010 : qC010.run scC01 [] aC010 [fC010a] = true := by decide +kernel

noncomputable def tC010 : Tr := srch% scC01 (root true 36) "trutttttzmtmmttmmttmmmtttmmtmtm1mmtttm1mm1mtmmt1tm1mm0mm1tmm0tmmmtttt1t1mmm0mtmm1m0mmmmtmmttttmttmmmtmtmmttmmttmmt0mmmtttt1mm1mmmmtmmtttttmttm0mtm0mtm0m0tmt0mt0mt0mt0mummm0ummmummmummmummmummmuzmmtt0m0tm0mt0mt0m0tmt0m0tmummmummmmummmmmuzmm0mm0mmttm0mmt00tmmtmt0m0mtmt0mtmtmmmm0tmt000ttmtm0mmtt0tm0m0mmmtt00m0ummmmmmmmmmtmtmmmttm0mtm0mmt0mummmm0tmmmtt0t0t0mm0mtmt0mmmm0ttm0mmttttt0mmmmmmm0ttmmmmtmmt0t0mtmmmm0tt0mmmmtmmt0tt0mmmmm0tmmmtt0tm0mmtmm0t0mm0t0mm0tmmmtmtmmttmm0mmt0t0tmtmmtmm0tmmttmmmttm0mm0mtmmtt00m0mm00mmmmmttt0mmmtmmmttttttttt0q0;q0;mmmmmmttm0tmmmtmmtttm0mm0mmt0tmmm0ttmmmtm0mmtttt0m0mmmmmmrtttttmtmmttm0tmmmtm0mmttt0mtmm0tmmm0ttmmmt0mm0mmt0tm0mmtt0mmmm0tmmt0mmmttt0tmmt0mm0mm0mtmm0tt0mmmmttm0mtmm0tmmtmmttttt0mmmmmmmtttmmmmtttttttttm0mtmm0tmmmmmmttmtm0mmmttt0mmmmtm0mmttt0mm0mmt0mm0mmttttt0mmmmmmmttmmmtrtttmttt0mmmmt0mmmttt0mmmtm0mmt0tmmtmm0mttmmmttt0mtmmmmtmmttttttmt0tmmmmmtmmttmmtmmttm0mmtmmttt0mmmmmttttmttttmmmmmtttttmmmmtmmtmmttmmtttmmmmtmmmm"
theorem cC010 : scC01.run [] [qC010] tC010 (root true 36) = true := by decide +kernel

noncomputable def tC011 : Tr := srch% scC01 (root false 36) "trttttmmttmmmtttmm0mm0ttmmtmmtmtmmtttt0mmmmmmrttttmttttmmmmmttttmmmmtmmtttmm0tmmmt0tmmm1tmmtm0mmttt0mtmmmtmmt0mmmttttttttmmmmmmttmmtmmtttmm1mmtt1mm1m0mm1tmm0mmttt1m0mtm1mmmmtmmttttmttm0tmtmmmmttmmtmmtttmm0mmtttmmmmttmmmttrttmtmmtt0tmmmmtmmttmttm0mtm0mmttt0m0m0mmmmmttmmtmmtttmmtmtmmtttmmmmtttmmtmmmtmmm"
theorem cC011 : scC01.run [] [] tC011 (root false 36) = true := by decide +kernel

end AK
