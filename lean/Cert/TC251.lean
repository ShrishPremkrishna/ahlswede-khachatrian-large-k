import Cert.TC250

/-! # The search tree of box C25, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC250 : Tr := tieT% scC25 3 0 "AmAABmBBBCmCCCAAmBmmmmmmmmmmm"
noncomputable def fC250a : Tr × Tr := (tieT% scC25 3 1 "m", tieT% scC25 3 2 "m")
noncomputable def fC250b : Tr × Tr := (tieT% scC25 3 3 "m", tieT% scC25 3 4 "m")
noncomputable def fC250c : Tr × Tr := (tieT% scC25 3 5 "m", tieT% scC25 3 6 "m")
theorem rC250 : qC250.run scC25 [] aC250 [fC250a, fC250b, fC250c] = true := by decide +kernel

noncomputable def aC251 : Tr := tieT% scC25 1 0 "AmAAAAmmmmm"
noncomputable def fC251a : Tr × Tr := (tieT% scC25 1 1 "m", tieT% scC25 1 2 "m")
theorem rC251 : qC251.run scC25 [] aC251 [fC251a] = true := by decide +kernel

noncomputable def aC252 : Tr := tieT% scC25 3 0 "AmAABmBBBCmCCCAAmBmmmmmmmmmmm"
noncomputable def fC252a : Tr × Tr := (tieT% scC25 3 1 "m", tieT% scC25 3 2 "m")
noncomputable def fC252b : Tr × Tr := (tieT% scC25 3 3 "m", tieT% scC25 3 4 "m")
noncomputable def fC252c : Tr × Tr := (tieT% scC25 3 5 "m", tieT% scC25 3 6 "m")
theorem rC252 : qC252.run scC25 [] aC252 [fC252a, fC252b, fC252c] = true := by decide +kernel

noncomputable def aC253 : Tr := tieT% scC25 3 0 "AmAABmBBBCmCCCAAmBmmmmmmmmmmm"
noncomputable def fC253a : Tr × Tr := (tieT% scC25 3 1 "m", tieT% scC25 3 2 "m")
noncomputable def fC253b : Tr × Tr := (tieT% scC25 3 3 "m", tieT% scC25 3 4 "m")
noncomputable def fC253c : Tr × Tr := (tieT% scC25 3 5 "m", tieT% scC25 3 6 "m")
theorem rC253 : qC253.run scC25 [] aC253 [fC253a, fC253b, fC253c] = true := by decide +kernel

noncomputable def aC254 : Tr := tieT% scC25 3 0 "AmAABmBBBCmCCCAAmmmmmmmmmmm"
noncomputable def fC254a : Tr × Tr := (tieT% scC25 3 1 "m", tieT% scC25 3 2 "m")
noncomputable def fC254b : Tr × Tr := (tieT% scC25 3 3 "m", tieT% scC25 3 4 "m")
noncomputable def fC254c : Tr × Tr := (tieT% scC25 3 5 "m", tieT% scC25 3 6 "m")
theorem rC254 : qC254.run scC25 [] aC254 [fC254a, fC254b, fC254c] = true := by decide +kernel

noncomputable def tC250 : Tr := srch% scC25 (root true 36) "trttttmttm0m0mt0m0mtmtmt00mtmtm0t0ummumtm0tm0mmmmmummumtm0tm0mmmmtm0ummumtm0tm0mmmmmmummumtm0tm0mmmummmt0mummumtm0t0mtmmmtm0t1m0mtm1m0mmmtm10mm0t1m0tmmm1m0mt1m0mmmtm1m0tm0mmmm0tm0m0m0mttm0mt0mtummummmummummmt0mummumtmmmummumtmmmummumtmmmummumt0t0tmmm0mt1m0mmmtm0tm1m0tmmmmt0m0mt1m0tm1m0mtm1m0mmm1m0mt10mm0t1m0tmmmmtm1m0tm1m0mmmt1m0m1m0mt1m0tmmm1m0mt0m1mrmmmmmmmuttmmt0mmmrmtttt0mq0;mmmmttmmmtt00mtm0mm0mutmmt0mtt1m0tm1m0mmm0m1mt1m0tm0mmm10mm0t1m0mtmmm1mtm01m0mtmmmtt0mt1m1m0m1m0m10mtmm0t1m0mtmmmt1m0tm1m0tmmmm1m0mt1m0tmmm1m0mtrmmmmmmmmmmmtt0mm00tmmmtmmt0t0m0mtmmm0ttmmmtmtmm0mtm0mmtt0tm0mmttmmm0tm0mmt0tmmmmtt0mtmm0mm0t0mmmtmmttt0tmmtmm0tm0mmtm0mmt00mm0mtmm0mt0mmmtt0mt0mmtmmmmttttttttt0mq1;mmmmmtmurmtttt0mq2;mmmmttmmmsttt0mtq3;mmmmtmmmtt0tm0m0tmmmmmmtt0mm00tm0tmmmmmt00mmm0mtmmttt0mm0mm0mtmmt0tmmm0tmmmttt0mm0tmmm0t0mmmtmmtt0mmmmrttttt0ttmmmmmt0tt0mtmtm0t0m00mtmtm0mtm0mrmmmm0mrmmm0tm0rmmmtm0rmmmtm0rmmmtm0rmmmrmmmt0mt0mtm0m0mm0tm0mtm0mrtmmmmrtmmmm0tm0tm0tm0rmmmmmt0mt0mrttmmmmmrttmmmmmrmmmrtmmmmtrttt0mmmmmtmmmmmm0tmmmtt0ttmmmm0mtmtmm0tt0mmmmtmmttt0mm0mm0tmmm0ttmmtmmtmmttt0mtm0mmttt0mmmmmmmtttttttmmmtmmtrttmt0mm01mm0mmttt1m0mm0mmmmtmtmmmtmmtt0tmmmt0mtmmt0mmmt0mm0mmttt0mmmt0mm0mmttm0mm0mmttt0mtmmttt0mmmmmmmtrtttttmmtmtm0mmttt0mmm0mtmmtt0mmm0mmttt0mm0mm0mmt0mm0mmttt0mm0mm0tmmmt0mtmmmttttttmtmmmtmmttmmtm0mmtttt0mmmmmt0mmmtttmmtmmttmtmmmttttmttmtmtmmmtttmmmtmmtttmmmtmmttmmmmm"
theorem cC250 : scC25.run [] [qC250, qC251, qC252, qC253] tC250 (root true 36) = true := by decide +kernel

noncomputable def tC251 : Tr := srch% scC25 (root false 36) "trtttttmmt00tmtmmmmtm0mmttm0tmmmt0tmmm0mtmmtttm0mmt0mmmt0mtmm0mmtt0tmmtmm0ttmmmmtt0mmmmttttttzmmt00tmtmtm0tmmmttmmmmrsttttt02mmq0;0mmmmmmtmtmmtmmtmtm1mmmttt0mmm0ttmm0ttm00m0mtmtmmmrt0m0mt0mmmmt0mmmmtmtm0r0mt0m0mm0mtmmmm0tmtm0tmtm00t0r0m0mtmmmmmr0m0mtmmmmmmmmtm0tmmmt0trt0mt01mmm1m0m1mmtt0m0mmmm0mmm0mt0mmmt0mtm0mtmmm0mtm0mmtt0ttmmmtm0mm0mttm0mm0mmtt0mtmm0mm0tmmtmmttt0mtmm0tmmtm0mmt00mmt0mmm0mtm0mmtt0mtmt0mmmmmrtttttmmtt0mmt0m0tmmmmtmmtt0tmmm0mmt0mm0mmttt0mmmtmmt0mm0mmtt0mttmmmmmttttttzmtmmttmt0mmm0mtmmtt0tmmm0mmt0mm0mmttt0mmm0mmt0mtmm0mtmmtt0mtmmmmtttttmtmmttmtmmmttmmtmmttmmttmmmmm"
theorem cC251 : scC25.run [] [qC254] tC251 (root false 36) = true := by decide +kernel

end AK
