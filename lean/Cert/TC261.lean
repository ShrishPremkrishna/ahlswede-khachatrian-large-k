import Cert.TC260

/-! # The search tree of box C26, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC260 : Tr := tieT% scC26 3 0 "AmAABmBBBCmCCCAAmmmmmmmmmmm"
noncomputable def fC260a : Tr × Tr := (tieT% scC26 3 1 "m", tieT% scC26 3 2 "m")
noncomputable def fC260b : Tr × Tr := (tieT% scC26 3 3 "m", tieT% scC26 3 4 "m")
noncomputable def fC260c : Tr × Tr := (tieT% scC26 3 5 "m", tieT% scC26 3 6 "m")
theorem rC260 : qC260.run scC26 [] aC260 [fC260a, fC260b, fC260c] = true := by decide +kernel

noncomputable def aC261 : Tr := tieT% scC26 1 0 "AmAAAAmmmmm"
noncomputable def fC261a : Tr × Tr := (tieT% scC26 1 1 "m", tieT% scC26 1 2 "m")
theorem rC261 : qC261.run scC26 [] aC261 [fC261a] = true := by decide +kernel

noncomputable def aC262 : Tr := tieT% scC26 3 0 "AmAABmBBBCmCCCAAmmmmmmmmmmm"
noncomputable def fC262a : Tr × Tr := (tieT% scC26 3 1 "m", tieT% scC26 3 2 "m")
noncomputable def fC262b : Tr × Tr := (tieT% scC26 3 3 "m", tieT% scC26 3 4 "m")
noncomputable def fC262c : Tr × Tr := (tieT% scC26 3 5 "m", tieT% scC26 3 6 "m")
theorem rC262 : qC262.run scC26 [] aC262 [fC262a, fC262b, fC262c] = true := by decide +kernel

noncomputable def aC263 : Tr := tieT% scC26 3 0 "AmAABmBBBCmCCCAAmmmmmmmmmmm"
noncomputable def fC263a : Tr × Tr := (tieT% scC26 3 1 "m", tieT% scC26 3 2 "m")
noncomputable def fC263b : Tr × Tr := (tieT% scC26 3 3 "m", tieT% scC26 3 4 "m")
noncomputable def fC263c : Tr × Tr := (tieT% scC26 3 5 "m", tieT% scC26 3 6 "m")
theorem rC263 : qC263.run scC26 [] aC263 [fC263a, fC263b, fC263c] = true := by decide +kernel

noncomputable def aC264 : Tr := tieT% scC26 3 0 "AmAABmBBBCmCCCAAmmmmmmmmmmm"
noncomputable def fC264a : Tr × Tr := (tieT% scC26 3 1 "m", tieT% scC26 3 2 "m")
noncomputable def fC264b : Tr × Tr := (tieT% scC26 3 3 "m", tieT% scC26 3 4 "m")
noncomputable def fC264c : Tr × Tr := (tieT% scC26 3 5 "m", tieT% scC26 3 6 "m")
theorem rC264 : qC264.run scC26 [] aC264 [fC264a, fC264b, fC264c] = true := by decide +kernel

noncomputable def tC260 : Tr := srch% scC26 nC260 "rttttmt0mtmtm0tm0m0mt0mtmt0mtm0rtmmt0mm0mtm0m0mmmtm0rtmmt0mm0mtm0m0mmmrtmmt0mm0mtm0mtm0mmm0tm0m0mtrmt0tmmm0mt0tmmm0mtmmmrmt0tmmm0mt0tmmm0mtmmmrtmmt0mm0mt0tmmm0m0mmmt0mr0mmt0tmmm0mt0tmmm0mtmmmrmt0tmmm0m0mtmt0mmtmmmtm0t0tm0t0tm0tm0rtmmt0mm0mtm0mtm0mmmmmmrtmmt0mm0mtm0mtm0mmmtm0tm0tm0rtmmt0mm0mtm0mtm0mmmrtmmt0mm0mtm0mtm0mmmmmmrtmmt0mm0t0mtmmmt0tm0tm1m0mmmm0t0mtm1m0mtm1m0mmmtm0t1m0tm1m0mmm0m1mt1m0tm0mmm10mm0t1m0mt1m0mmmmtm10mm0t1m0mmmtm1m0tm1m0mmmmmtm0tm0t0tm0rmt0mm0t0mtmmmt0tm0tm0mmmm00mttm0tmmmt0mt0mmmmtm0tm00tt0mmmmtm0mt0tmmmmtm00tm0tm1m0mmmmmmmtm0rmt0mm0t0mtmmmt0tm0tm0mmmm0t0t0mtmmmtm0tmmm0mt0m0mtmtmmmtm0tm0t00mtmtmmm0m0tt0mmmmtm0t0mtmmmtm0mtmmmmmrmt0mm0t0mtmmmt0tm0tm0tmmmmm0t0t0mtmmmtm0tm0m0mmm0mt0mt0tmmm0m0tmmmmtm0tm0t00t0mmmtm0tmmmm0m0ttm00mtrmmmm0tmrmmmm0mtt0mrmmmmmtm0ttm0rmmmm0trmmmmtrmmmrmmmtm0tmrmmmmmmmmrmt0mm0t0m0mtmtmmmt0tm0tm0tmmmmm0t0t0mtm0m1mtmmmtm0t0tmmm0m1tmmt01mtmmm0m1mtmmm0m0mtt010mm0ttm1m0m1m0mmmtm10mm0t1m0tmmmmtmtm0m1mrmmmm0tt1m0m1m0m1m0mtrmmmmmm10ttmmmtm1m0mmt01tm0m1m0mm0t10tmmm0trmmmrmmmtmrmmm1m0mtrmmmmtm1tm0mrmmm0trmmmrmmmtmrmmm1m0tm1m0tmrmmmmm0t1m0m0m1trmmmmtrmmmrmmmm10ttm1m0mmmtmtm0m1mrmmmrmmmttt0m1m0m0m11m0mtrmmmm10mtrmmmrmmm0trmmmmrmmmmmmtm0t0tm0tm1m0tm1m0tm10rmmmm0rmmmrmmmmmmm0rmmmtm0tm101m0tm1m0tmrmmmmmm010t1m0tmrmmmm10trmmmrmmmtmrmmmrmmmtm1m0tmrmmmm0rmmmt1m0tmrmmmm10trmmmrmmmtmrmmmrmmm1m0tm1m0tmrmmmmmmmmtm0t0tm0rmt0mm0t0mtm0mmmt0tm0tm0tm0mmmmm0t0t0m0tmmmmtm0tm00mtmmtm00tmmmmm0mt0t0m0mt0tmmmt0m0mtmmmmt0tm0tm00mtmm0tmrmmmmmm00t0mt0trmmmmtrmmmrmmmmmrmmm0tm0rmmmtm0trmmmrmmmtmrmmmmt0m0mrmmmmtm0tm0t0t00tm0tmrmmmmmm0rmmm0tm0trmmmrmmmtmrmmmmmrmmmmmmmmrmt0mmrmtttmmmmmmtm0tm0rmt0mmrmtttmmmmmmmmmrtt1tm1mm0mtmm1tt1mmmm0tmmmtt1mmmmstt0m1mmmmttt0mtq0;mmmmttmmmmtt0tmm0mm0ttmm00m0mtmtmttm0mmttt0m0mmmmmtm0tmtm0tm0t0t0mmmmr0mmtmmmmmtmt00mmm0r0m0mttmmm0m0mtmmmtm0tm0t0tm0r0mm0m0mtmmmr0mm0m0mtmmmmr0mm0m0mtmmmmmtm0mmrtt1t1tmm01mmm1m0mt1m0mm1mm0tm1mmtmm1t1m0mt1mmmm0t1m0mmm1m0mmt01mmt1m0mmt1mmm11mm0mmtt1t1m0mm1m0m1mtm0mm0tm10mmm0mm1t1m0mt1mmmm0t0m1ttmmmmm1ttmmmtmmt0m1mtmtmm01mmm0tm0mmtmmtt0t0mm0ttmmttmmmmttmmt0mm0mm0t0mm0tmmtmmt0mtmtmmt0mm0mmt0t0tmmtmm0tmmtmmt00mmtt0mmmm0tmmtmm0ttt0m0mmmm0mmt00mm0tmmm0mttm0mmmttt0t0mm0mmt0mtmm0mm0t0mm0mmt0mm0mm0tt0mm0mmmtt0mm0mmt0mm0mmtt0mt0m0mmt0mmmmmttttttttt0mq1;mmmmmttm0000trt0mmmt0tmmmmmt0t0trtmmmmmmmmmmmmmrstt0m2mmmmttt0mtq2;mmmmttmmmsttttt02mmq3;0mm0mmmmmtmtmmtmmmttm0t0mm0t0mm0mrt0mmmt0mmmmtmtm00ttm0t0tm0t0rtmmtmmmmrtmmtmmmtm0rtmmtmmmmmrtmmtmmmmr0mm0mtmmmtmt0tm0tm00tmr0mm0m0mtmmmmmmm0r0mm0mt0mt0mmmmmtm0tm0t0r0mm0mt0m0mtmmmmmr0mtmm0mt0m0mtmmmmmmmmt0t0t0mtrtt0mmmmtttmmmmm0mt0mt0mt0mt0trmmmmrmmmmmmmmt0rt0m0mtmmmt0m0mt0mtm1m0mm0mmmmt0t0t0tmmmmmmmm0rttmmmtttmmmmmm0m0mm0tm0mmmrt0mt1mm0mm01mmmt01mmt1mm1m0mm1mm0mmttt0mm0mm0tm0mmt0mm0mmtt00mmt0mmm00mmm0tttmmmmt0mmmtttt0m0mm0mm0mm0tmmtmmtt0mmmmrtttttttmmm0tmtmmmtt0mmt0m0tmm0mm0mm0tmtmmmtt0t0mtmmt0mmt0mmmtmm0tmm0tmmtmmt0tmmtmm0t0mmmtm0mmttt00mtmmt0tmm0mmt0mmm0t0mm0mmtmm0tttmmmmtt0mm0mmtmmt0tmmtmm0tmmtmmttt0mtmmttt0mmmmmmmttttttmmmtrttm1mtm0mmtt0mmmmtmtmmtmm0mmtt0t0mmt0mmmm0mtmt0mmmt0mm0mmttt0mtmm00mmmt0mm0mmt0mm0mmtt0mtmmmmtrttttttmmmtmtm0mtm0m0mtm0mmttt0mm0mm0mmt0mm0tmmmttt0mm0mmt0mm0mmt0tmmtmm0tmmtmmttt0mtmm0mmt0mm0mmt0mtmmmtttttmmtmmttmmtmmttt0mmm0mmtt0mmm0mmttt0mmmtm0mmttmmmttttmtmmtttmmtmmtmmtttmmtmmmtttmmmmm"
theorem cC260 : scC26.run [] [qC260, qC261, qC262, qC263] tC260 nC260 = true := by decide +kernel

noncomputable def tC261 : Tr := srch% scC26 (root true 36) "tp0;m"
theorem cC261 : scC26.run [nC260] [] tC261 (root true 36) = true := by decide +kernel

noncomputable def tC262 : Tr := srch% scC26 (root false 36) "trtttttmm0ttm0tmmmt0ttttttmmmmmmmmmmttm0tm0mmmt0t0mm0mtmmmrt0mt1mm1m0mm1m0mmt1m0mt1mm1mm1m0mm0mmtt0t0mm0mmtmmt0mtmm0mmtt0mtmm00mmm0tttmmmmtm0mmttt0mtmm0mm0tmmmtt0mmmmrtttttmt0mmt010tmmtmtmmm01tmtm0mmmtmtm0mmuttq0;mmmt0mmmttttt0mt0mmm1mmmmm01tmmmmtt01ttm1mmt011mmm1mm1m0mt11mmm1m0mmtm10mmmtm0mm0tt11m0m1m0mtmm1m0mmmmt0tmmmtm0mmtttt1m0m1m0mm0mm1mm01mmm1tmm0mmttt1tmm0tmmtm0mm1m0mt1mm1m0mmtt01mm0mm01mmm01mmmt1tmm0tm1mmtm1mm0t11mmm1mmttmmmttt1m0mt1mmttmmm01tmmtmmmt1tmm0mm0t1mmm0mmtt1m0mtm1mmtt0mmmmmttttmttm1mmtmmtt01t1mmmtmmmt1m0mm1mmt1tmmt0mm0mm1tmm0tmmmttt1tmm0tmm1mm1tmm0m1m0mtmmt1tmm0tmmt1m0mmm1tmm01mmmt1t1mm1mm0t1mmmt1mmt1mmm1t1mmm0t0mmmt1mm1mmttt1tmm0mt1mmtt1mmmm1tm1mm0tmmmt1tmm0tmmtm1mm0t11mmmm1mmt1mt0mtm1mmtt0m1mmmmmttttttzmmtt0tm0mmmrttmt1mmmmmm0mmtt0tmmtmm0ttm00mmmt00ttm0mmmtm0tmmmmmtmtmm0tmtmmtmmttt0mm0mm0ttmm0mmtm0mmt0mm0mmttt0tmmmtt0mmmmmmrtttttmmtt0tmmmt0m0tmmmmtmmtt0tmmtmm0m0mtmmt0mm0tmmmttt0mtmm0mm0tmmtmmt0mm0mmtt0mt0mmmmmttttttzmtm00mmmttmt0mmm0tmmtmmtt0tmmtmtmm0mt0mmmt0tmmtmm00mmtmmttt0mttmmtmm00mmm0ttmmmtmtmmt0mm0tmmmttt0mmttt0mmmmmmmtttttmtmmttmtmmmttmmtmtmmtttmmmtmmmm"
theorem cC262 : scC26.run [] [qC264] tC262 (root false 36) = true := by decide +kernel

end AK
