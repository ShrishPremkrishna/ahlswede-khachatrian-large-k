import Cert.TC230

/-! # The search tree of box C23, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC230 : Tr := tieT% scC23 3 0 "AmAABmBBBCmCCCAAmBCmmmABmmmmmmmmmmm"
noncomputable def fC230a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC230b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC230c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC230 : qC230.run scC23 [] aC230 [fC230a, fC230b, fC230c] = true := by decide +kernel

noncomputable def aC231 : Tr := tieT% scC23 3 0 "AmAABmBBBCmCCCAAmBCmmmABmmmmmmmmmmm"
noncomputable def fC231a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC231b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC231c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC231 : qC231.run scC23 [] aC231 [fC231a, fC231b, fC231c] = true := by decide +kernel

noncomputable def aC232 : Tr := tieT% scC23 1 0 "AmAAAAmAmAmmmmm"
noncomputable def fC232a : Tr × Tr := (tieT% scC23 1 1 "m", tieT% scC23 1 2 "m")
theorem rC232 : qC232.run scC23 [] aC232 [fC232a] = true := by decide +kernel

noncomputable def aC233 : Tr := tieT% scC23 2 0 "Amm"
noncomputable def fC233a : Tr × Tr := (tieT% scC23 2 1 "m", tieT% scC23 2 2 "m")
noncomputable def fC233b : Tr × Tr := (tieT% scC23 2 3 "m", tieT% scC23 2 4 "m")
theorem rC233 : qC233.run scC23 [] aC233 [fC233a, fC233b] = true := by decide +kernel

noncomputable def aC234 : Tr := tieT% scC23 2 0 "Amm"
noncomputable def fC234a : Tr × Tr := (tieT% scC23 2 1 "m", tieT% scC23 2 2 "m")
noncomputable def fC234b : Tr × Tr := (tieT% scC23 2 3 "m", tieT% scC23 2 4 "m")
theorem rC234 : qC234.run scC23 [] aC234 [fC234a, fC234b] = true := by decide +kernel

noncomputable def aC235 : Tr := tieT% scC23 3 0 "AmAABmBBBCmCCCAAmBCmmmABmCmmmmmmmmmmm"
noncomputable def fC235a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC235b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC235c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC235 : qC235.run scC23 [] aC235 [fC235a, fC235b, fC235c] = true := by decide +kernel

noncomputable def aC236 : Tr := tieT% scC23 2 0 "Amm"
noncomputable def fC236a : Tr × Tr := (tieT% scC23 2 1 "m", tieT% scC23 2 2 "m")
noncomputable def fC236b : Tr × Tr := (tieT% scC23 2 3 "m", tieT% scC23 2 4 "m")
theorem rC236 : qC236.run scC23 [] aC236 [fC236a, fC236b] = true := by decide +kernel

noncomputable def aC237 : Tr := tieT% scC23 3 0 "AmAACmCCCBmBBBAAmBCmmmABmmmmmmmmmmm"
noncomputable def fC237a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC237b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC237c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC237 : qC237.run scC23 [] aC237 [fC237a, fC237b, fC237c] = true := by decide +kernel

noncomputable def aC238 : Tr := tieT% scC23 3 0 "AmAABmBBBCmCCCAAmBCmmmABmmmmmmmmmmm"
noncomputable def fC238a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC238b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC238c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC238 : qC238.run scC23 [] aC238 [fC238a, fC238b, fC238c] = true := by decide +kernel

noncomputable def aC239 : Tr := tieT% scC23 3 0 "AmAABmBBBCmCCCAAmBCmmmABmmmmmmmmmmm"
noncomputable def fC239a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC239b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC239c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC239 : qC239.run scC23 [] aC239 [fC239a, fC239b, fC239c] = true := by decide +kernel

noncomputable def aC2310 : Tr := tieT% scC23 2 0 "AmAABmBBBAAmBAmmmBmAmmmmmmm"
noncomputable def fC2310a : Tr × Tr := (tieT% scC23 2 1 "m", tieT% scC23 2 2 "m")
noncomputable def fC2310b : Tr × Tr := (tieT% scC23 2 3 "m", tieT% scC23 2 4 "m")
theorem rC2310 : qC2310.run scC23 [] aC2310 [fC2310a, fC2310b] = true := by decide +kernel

noncomputable def aC2311 : Tr := tieT% scC23 3 0 "AmAABmBBBAAmBAmmmBmAmmmmmmm"
noncomputable def fC2311a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC2311b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC2311c : Tr × Tr := (tieT% scC23 3 5 "AmABmBBABABAq0;BmttABtmmmmABmmmmmBmABtmmmmmmmmm", tieT% scC23 3 6 "m")
theorem rC2311 : qC2311.run scC23 [qC2310] aC2311 [fC2311a, fC2311b, fC2311c] = true := by decide +kernel

noncomputable def aC2312 : Tr := tieT% scC23 3 0 "AmAABmBBBCmCCCAAmBCmmmABmmmmmmmmmmm"
noncomputable def fC2312a : Tr × Tr := (tieT% scC23 3 1 "m", tieT% scC23 3 2 "m")
noncomputable def fC2312b : Tr × Tr := (tieT% scC23 3 3 "m", tieT% scC23 3 4 "m")
noncomputable def fC2312c : Tr × Tr := (tieT% scC23 3 5 "m", tieT% scC23 3 6 "m")
theorem rC2312 : qC2312.run scC23 [] aC2312 [fC2312a, fC2312b, fC2312c] = true := by decide +kernel

noncomputable def tC230 : Tr := srch% scC23 nC230 "rutttmtmtmt2mm2m1mmttt2mmt0mmmttm2m0mm2tm2tm2m1mm1mm1tmm0tm02mmmmtuuttmt4mm4tttmmmm0tt3mmmmmttt4mt3m1mmm2mmmmmtt3t0mmt3m2mmm23tmtmmm1m0mtmtmmmmmtttt0222m1m0mm1mmmmmmmmtt2m1m0mummm2mm0mmtttt2mm2m1mmt2m1mm2m1mmtt2m1mm2mm2mt1mm1mmttt2mt1mmm2mm2m1mmt2m1mm2m1mmttmttttm2mmt2m0mmmmtmmtttt2mm2mm2mtmt1mmmtmmtt0mm2mmt2mm0mmttttmtt1mm1m0mm1tmm0tmmmtt1tm01tmmmm0mtm1mm1t1mmm0tmmmt1m0mm1t1mm1m0mm0tmmtm1mmttt011tmm0tm0mmm10mtmmm1mm1t11mm0mm11mm0tm0mm1mm0t10mmm011mtmmt0mm0mm1tmmmt0mm0mmt11ttmmm0ttmmmttm1mmt1mmtt1m0m1mmmm00tt1ttmmmtt1mmmmmm1t0mm0mmtm1m0mm01tm1m0mmmm11m0tmmm001mtmmtm1mm1mmt11tmt1mmtt0mmmmt00mmtm1mm0mt1m0mm1m0mtm1mm0t1t0mm0mm0mt1mmm01tmmtmm1tmtm0m11mmmmt1tmm0mm011mtm0mmtmmtm0mmt11m0m0mm00m1t10mtmm0mt10mmm0mmtt0m1m1mmmmt1mmttmmm1t1t1tmmm1m0tm1mmttm1011mmmmm1t1m0tm10mtmmmtm1t01tmummmmm1m0tmummmtmummm0tmtm10mummmmm1m01m0mttm1mmt1m0mtummmummmmummm0tm10tm10mtm01mm1tummmummmtmummmmt10tm0m1tmummmmtm01tummmummmtmummm1tummmummmtmummmm01t01tummmummmm1ummmtmummmummmtm10mtummmummmmummm0mtm10mtm10mtmummmmmtm1t1tm1tmummmmm1ummm0ttm10ummmummm0ummmmummmtm1tummmummm0tmummmm0tm10tm10tummmummmtmummm0mmmmm0tm0m1tm10mmmmt1mm1tmmmttummmmm0t10mmmtt10m0mmmmmt1t1mm1tmmtm0m1mm0mtm1mmtt11m0m0mtmm0m101tmtmmmm0m1mmmm11m0mm0m1mmttt1t1m0tmmm1tmm0mm010tmmtmmtmmtm1mm1t11m0mm0mtmm11mm01mm1mm0t0mm10mmm1tmmt0mmmt1t1m0mtmm1mm0t0mm1mm1mm1t1mmm0tt0mmmmtmmt1ttmmtmm0t0mmmtmtmm1tmtmm0tmmtmmrrttttmttm3mm3tm3mmt1mm1mmtt2t3mmm1mmt1mm3mm2mmtt3m12mmm23tm3m2mmtmm1m0mmt23t2mmt1mmmt1mmt1mmm1t3mmtmm0tmmtmm3m2m1m0mt3mm3mmttt3m12mmm03tmm12tmmmmm3ttm3mmtmm12tmt3mmmtmm0tmmtm1mmt3tmm2tm1mm1tmm0tmmt3mm2mm3tmm12tmmm0mt3mm3mmttttmttm1mm3tm3m1mm12tm31mmmtm3m1mm0mtm3mmtt1t3t2mmtt3mmmm2t31mmmttmmmt23mmmt3mmmm0ttmmmt3tm3mm2m0mtm3mm1tt33m2mm2mmmm0ttmmmt3tm3mm2m1m0mtm3mm3ttt3m2mmmmm2m1tttmmmm0ttmmmt3m2m1m0mm3m2m0mt3m2m1mmtt1mmmmttt3m1m0mm3m2m1mm1mm1mmt3mm3mmtt3m2m1mm3t3mm3m1mm12mm0mmt23t3m2mmt2mmmtmt31mmmm1tmtmm0tmmtmm3m1m0mtm3mmttt3m1mm3m12mmmt3m12mm0mm3m12tmmm0m3mmt3mt1m0mm2mt1m0mm1mm3m12mm0mmtttt2mmm2tmtmmtmt01mmmmt2mtm0mmt12mmm2m01mmmtt1t2mm2mmtmmt12mmm2m0mmt2mt0mm0mm2m01mmmrttttmttm3mm3tm3m0mm02tm30mmm1tm3m1mmmtm3mmtt3tt2mmtt3mmmmm0t2t30mmmttmmm1t23mmmt3mmmtmmmt3tm3mm2m1m0mtm3mm3tt3m2mmmm0tt2m1mmmmt3tm3mm2m1m0mtm3mm3ttt3m2mmmmm0ttt2m1mmmmmt3m2m01mmm3m2m1m0mt3m2m1mmtt3m0mmmmttt3m0mm3m2m0mm3m2m0mm3mmt3mm0mmtt3m2m0mm023t3mm3m02mmmm1mmmt23t3m2mmt2mmmtmt30mmmm01tmtmmtmmtmm023mmmtm3mmttt3m02mmm3m02m1mmmt023mm1mmm03m12tmmmm3mmt3mt02mmm2mt0mm0mm03m2m1mmmttttmt2mm3tm2mm1m0mtm1mmtt3t3mt2m1mmtmmm2t31mmmm1tmm0t3mmmt3tm3m2m1mm2m1m0mt2mm23mm1m0mm3tt2m1m0m2mmmm2tt32mmmmm1tmm0tt3mmmmt3t3m0mm3m2m1m0mtm3m2mm2tm32m1m0mtm2mmm1m0tm0m3tm0m3mm2mmt3m02mmm23tm3m2m1mmtm32m1mmm1m0tm0m2mmtm3m2mm3ttt3m2m1m0m2m1mmmmm2ttt32m1m0m32m1m0m2mmm2mmmmm1ttmmm0ttt30m0m2mm0m2mmmmmrtmmmm3mt2m1mt0mt3m2m1m0mtt3mmmmm0mm2m1mm1tmmmtt23mm1mmt3m2m1mm33m2mm2m01mmm3tt2m1mmt2mmmm1t2tmtmmtmtmmmt0tmtmmm0mtm3mmttt3m2m1mm3m2m1m0mmt3m2m1m0mm23mm1m0m3mmtt2m1m0m2mm3m02mmm3m2m01mmmtttttttttt2m1q0;0mq1;1m0m1m0mm1m0m1mm1m0mm1mmmmmtttmm2m1mmt2m1tmtmmm2mmtt1mm2m1mmt2tmm1m0mm2mmttt1mm2m1mmt1mm2mmt2m1mm2m1mmttttmttm1m0t1mm10tmmm010mtmt1mmmmmmtt10mm0mm1mmmttmm1mtm0mmttt0101tmmmtmmtm1m0mm1mmt10mmt01mm1mmm1mm01tmmmmt01mmm1tm1mm0mtmmttt1tmm0mm1tmm0mm1m0tmmmt01mmm1m0mmtrttttmtmmt1tm0mmmtt1t0mmmm1mm1mmtt10mmm10tmmtm10tmttmmmm0mm0m1mmt1t0m1m0mm0mmt0mmm10t1mm1mmtmm01mm1mmtt1t0t1mmmt1mm10mmm0m1t0m0mmt0mmm0mtmttmmm0ttt1mmmm1mmtm1tmtt0mmmmtm0mm10t1mmtt1mmmmt1m0mm1m0mmt01mmtm1mm0m10mtm1m0mmtm0mmt10tm1mmt1mm1mmt0m10mmt0m10mm0mtmm0m1m0mm0mm10t1mm1mmt1mm1mm0tmmtmmtttmtt1mm10tmmm0tt1mmmmtm1m0tmmmttt10mm0m10mmt0m1mmm1mmm10mmmtt1mm1mmt10mmm10tmm1mm0mmtt1t0tt1mmmm10mtmmm0m10mtmmtmtmmt0tmmtm0mm0m1mtmm1t0mm0mm0tmmtmmt10tm1mmtmmt0mm0mm10tmmtm1mm0tmmtmmttmt0tmmmt0mm0mmttt0mm0m0mm0tmmtmmt0mm0tmmmttt00t0mmtmmtm0mmm0t0mm0tmmmmt0tt0mmmmm0mmt0mm0mm"
theorem cC230 : scC23.run [] [qC230, qC231] tC230 nC230 = true := by decide +kernel

noncomputable def tC231 : Tr := srch% scC23 nC231 "rttmtm1tm0mm0tm1m0t1m0mm10t1m0tmmm1m0mtmmm0t10mtmtm1m0mmmt10ttmmm10t1m0tmmmmm0t10mtm0mmm10ttmmmt01t0mmmtm10msmmm0msmmm1mt1m0mm10smmmm0smmmsmmm0t1m1m0msmmmm1t0m1msmmmmtsmmm10msmmm0msmmm0tmmt10mtm10smmmsmmm0msmmmmsmmmt1m0tm0mmm10tm10tm1m0mmm0t10smmmm0smmmsmmm10smmmsmmmsmmmtm1m0smmmmm0smmmtm10tm1m0smmmmm0t10smmmm0smmmsmmm10smmmsmmmsmmmtm1m0smmmm0m10tm10mtm0tmm1t0m1smmmm0m1smmmsmmmtm10msmmmmmt10mtm0mmm1smmm0tm10tm10msmmmmt10msmmmm10smmmsmmm0smmmsmmm0mtm10msmmmmt10mtm10smmmsmmm0msmmmmsmmm0mtm10mtm10tm10msmmmmt0m1smmmm10smmmsmmm0smmmsmmm0mtm10msmmmmm10m10mt1m0mmm0msmmm0msmttmmmmt1m0tmtm1m0mmm10tm10tm1m0tmmmm0t1m0t01mtm1m0smmmmm10t1m0smmmm10smmmm0smmmsmmmm0smmmt1m0smmmm01smmmsmmm1msmmmm10t10tm1m0smmmmm0t1m0smmmm10smmmsmmmsmmmtm1m0smmmm10mtm0mmsmmmtm01mtm1m0smmmmmsmmmtm1m0tm1m0tm1m0smmmmmmm0smtt0mq0;mmmtm10tm1m0tm1m0tm1m0smmmmmmm0t1m0t1m0tm1m0smmmmm10t1m0smmmm10smmmm0smmmsmmmm0smmmt1m0smmmm10smmmm0smmmsmmmm10t10tm1m0smmmmm0t1m0smmmm10smmmsmmmsmmmtm1m0smmmmsmmmtm1m0tm1m0smmmmmsmmmtm1m0tm1m0tm1m0smmmmmmmmts0tttmmmmmtt0t1t2mq1;mmmtq2;m0mmmmt0mmmsttttt012mq3;mq4;02mm2m0mm0m2mmmmtmmtmtmmttmt1tm1tmt1mmm0mmmtmmtmt1mmmtttm00tmtm00tm0t0tm0r0tt0mmmmtmtmmrmmmmtm0r0tt0mmmmtmtmmrmmmmr0tt0mmmmtmtmmrmmmmmrt0tmmmt0mmmrmmmmtm0t0tm0r0tmmtmtmmrmmmmr0tmmtmtmmrmmmmmrt0tmmmt0mmmrmmmmtm0t0r0tmmtmmrmmmmmrt0mmt0mmmrmmmmtm0rt0mmt0mmmrmmmmrt0mmt0mmmrmmmmmmmmrtt10tmmm0mtm1m0mtmtmmt10mmmm0mmtt10tmmt10tmt10m10mtm10m1t0m1tm0m1tm0mrmmmmm0m1rmmmt0m1t0mrmmm0rmmmrmmmtm0mrmmmt0m10mrmmm0mrmmmmtm0m1tmt0m10mrmmmmmmmmm10mtmmmrmmm0mtm01mm1t10mt10mt10mtm10m1tm0mrmmmmmm101tm0m1tm0mrmmmmm1t01tm0mrmmmm1rmmmt0mrmmm0rmmmrmmmrmmmt0m1tm0mrmmmm01tm0mrmmmmrmmm0m1tm0mtm10rmmmrmmm0mrmmmmm10t10mtm10mtm10rmmmrmmm0mrmmmmm101tm0m1t0mrmmm0rmmmrmmmtm0mrmmmmrmmm0mtm101tm0mrmmmm1t0mrmmmrmmmt0mrmmm0rmmmrmmm0m1tm0mrmmmmrmmm0m1t0mtm101tm0mrmmmm1t0rmmmrmmmrmmmt0mrmmm0rmmmrmmm0m1tm0mrmmmm01t0m1tm0mrmmmm01tm0mrmmmm1rmmmt0mrmmm0rmmmrmmmtm0mtm10mrmmmmrmmmtm0m1t0mtm0m1rmmmrmmm01t0mrmmm0rmmmrmmmtm0mrmmmrmmmtm0m1t0mrmmm0rmmmrmmmtm0mrmmmm1rmmm0tm10mtm10m1tm0m1t0mrmmm0rmmmrmmmtm0mrmmmmmmt10tm10mtm10m1tm0mrmmmmmm1t01tm0m1tm0mrmmmmm1t0m1t0mrmmmrmmmtm0rmmmrmmmrmmmt0m1tm0mrmmmm01tm0mrmmmm1rmmmt0mrmmm0rmmmrmmmrmmmt0mtm10m1tm0mrmmmmm01tm0mtm10rmmmrmmm0mrmmmm1rmmmt0mtm10rmmmrmmm0mrmmm01t0mrmmm0rmmmrmmmtm0mrmmmrmmm0m1tm0m1tm0mt10mrmmmm10rmmmrmmm0mrmmmmm1rmmm01tm0m1t0m1tm0mrmmmm01tm0mrmmmm1rmmmt0mrmmm0rmmmrmmmtm0m1tm0mrmmmmmt10tm101tm0mrmmmm1t0mrmmmrmmmt0mrmmm0rmmmrmmm0m1tm0mrmmmmrmmm0m1t0m1tm0mrmmmm0tm10mrmmmm1rmmmt0mrmmm0rmmmrmmmtm0m1tm0mrmmmmrmmmtm0m1tm10mtm0m11t0m1t0mrmmm0rmmmrmmmtm0mrmmm01t0mrmmm0rmmmrmmmtm0mrmmmrmmmtm0m1t0mrmmm0rmmmrmmmtm0mrmmm1tm0m1tm0mrmmmmmmmrmmm0tmmt10tm1m0mmm0m1tm0tm1mmmtm0m1mtm0m1mmrttmmmmmt10mtmmt0mtmm0mm1mmmm0tmmm"
theorem cC231 : scC23.run [] [qC233, qC234, qC235, qC236, qC237] tC231 nC231 = true := by decide +kernel

noncomputable def tC232 : Tr := srch% scC23 (root true 36) "trtp0;ttt0mtmm0mtmmt0mm0mmtt0mmmmttttttttt0q0;q0;0mmmmmtmmp1;tt0tm0mmtmmt00tmmmm00mtmmmt00ttmmmmt0t0mmm0tmmm0mm00tmmmtmmtt0t0tm0mmm0tmmtmmtmmt0t0mmm0mm0mmttt0mtmm0mm0mm0tmmtmmttt0mm0mmt0mmmttmmmrtuttttmttmt1mmmtmmttt1mm1t1mmm0mt1mmmt1tmm0t01mtmmmmm1m0mmttttmmm1mm1tmtm1mm0tmmtm1mmttt1tmmt0tmtmmm0mm1mmt1mm1m0mmtttt1m0mmmm1mmt1m0mm1mmtttt0mm1mmt0mmmttmmmtt1mmmmttttmttmt1t0mmmmt1mmmttt1mmmmmtmtmt1mm1tm1m0mm01tmmmmtttt11mt0mmm0tmttmmmm1m0mtm1mmmtmmttmmt0mmtmmttttmmmtmmttmmmtttt0ttmmmm0ttmttmmmtmumtmtmmutmmmmmtt0uttmt1m0mmmmtmtmmtmmtm0m0mttmmtmtmm00tmmmt0mmmutt1t1mm1tm0mm0mtm0mmmt11m0m1m0tmmm10mtm10mmmm1mm1mtmmt1mm1tmmtm1mm0tmtmmmtt0t0m00mmmt0m00tmmmm0m0mmtmtmtmmt00mmtmm0tmmmtt0tmmm0mm0tmmmttt0mtmm0mm0mmt0mmmtttmmmmtstttttmtm0mmt0t10mmtmmmt01t0mmmtm0tmmmm1tmm0mt1tmmmt1mmmt010mmmt0mmm0mmt0t1mm10tmmm0mmtm01tmmmm0t10mtmm0mtmt1mmm10mtmmmt1m0tm0mmm1t0tmmmt0m1m0mmm0t0tmm1mmmtm01t1mm1mmmmttt010m10mmmm01tmmm0tt1mmmmtm0mm0t10mmm1mm01mmm01t0mm0mmtm0mmt0mm0mm0t1t0mm0mmtmm1mmt01mmtmmt0mtmm0mmtt0t1mm1mmt0mm0mm0t1mm1mmt1m0mm0mmt0tm1mmt1mm0mm0tmmt1mm0mmtttttmtm0m1mmt0ttmmmstmmtmmm0tmmtmmtt01mtmmm01tmmm1mm0t10mtmm0mm1mmt1tm11mmm0tmmmt011m0tmmtm1m0tmmm0m1mmm1t1m0m1m0mmm0m01tmmmmttt01mm1m0mt1mmm010mmm1mm01tm0mmtmmt1mm0mm0t10mm0mm10mmmt1mt0mm0mmt1m0mmmtt0t1tmmm1mmt1mm1mm0t1mmmt1m0mm1mmt0tmmt1mmm0tmmtmmttttttttm0mt0mt0mmmm0t0mmmmmmtmttmmmttmmtmmtttmmmtmmttmmmttt0mmmmmtrttrtttmtm0mmtt1tmm0tmmm1mmt1mmmtt1tmm0ttmmmtmtm1mm1m0mmt1t1mmm0tmmtmm1mt0mm0mmttmtmt1m0mm1mmtttm1mm1mmt1t1mmm0tmmtmmt1m0mm1mmttttmmttm0mmmt0mmtm0m0tmtmmmttt0tm0mmmm0mmtmmttt0tmmt0mmm0mt0mmmt0m0mm0mmtt0mm0mmt0mmmttt0mmmtmmt0mmmtttttttmtm0m0mmt0tmmmmmtmtm0mtm0mtm0mtm0mmttt00mmm00tmmttmmmtm0t0mmmm0tmmt0mmmt00tmmmm0tmmtmmttt0mm0mtmm0tmmtmmt0mm0mmtttmmtmmtmmttrtttmmtmttmmmtt0mmtmmt0mm0mmtttmtmmtmtmmtttmmmtm0mmttmtmmttmmtmmttmmtmmttmmmmm"
theorem cC232 : scC23.run [nC230, nC231] [qC232] tC232 (root true 36) = true := by decide +kernel

noncomputable def tC233 : Tr := srch% scC23 nC233 "urrtttttmtm1t0mmt231m0mmm1mmm0tmt2mmmttm2mm2t33mmm32m1m0mtm3mmtmm1m0mtm3m2mtm1mmttt1m0m2m1m0mt3t2m1mmm2tmm1tmm0tmtmmt3mm3tmtttmmmm2tmtmm1tmtmm0tmtmmtm3m0mmtt3m2m1m0m3mt2m1m0m2m1m0mmmmm1mmmtmmtt1m0mm1tm23mmm0tmmtmmt1m0mtmtmm1mmttt1m0mm1m0mmt1m0m3mmt1m0mm1mmt01mmm1m0mmttt1mt0mmm1m0mmt1m0mm1m0mmtt1mm1m0mmt1mmmtttttmttm1m0mmt01mm2m1m0mm1m0t2mmm23t2m1mm2tt3mmmm0tmmtm3m2m0mmtm0tmm3tm32m1mmmm01mtm0m23tm1mmmmt13mmm23tm2m0mmtm32mmm01mtm2mmtm2m0mmttt1m0mrttmmmmmt1m0mtmmm1mm1mmtt1mtmm1tm2mm0tmmmt1m0mtmt2mmm1m0mmttt1m0mm1m0mtmmt0mtmmt1m0mm0mmt1m0mtmm1m0mmttt0mm1m0mmt1m0mm1mmt1mtmmt1mmmttttttttttt0q0;q1;0m2m1mm0m2mm0mmmmmmttmmttttmmmmmttm0mmtmmtttmmmtmmtttmmtmmmrtttttmttm0mm01mtmt2mmmt2m0mm23t2m0mm2tt3mmmm1m0tmmt2mm3m2m1m0mmtm1m0m3tm32m0mmmm1m0tm230mtm3mmmmt2m1mm23tm03m2mmmtm32mmm1m0tm3mmtm2m1mmttt0mrttmmmmmt1m0mtmmm0mm0mmtt01mmm01tm2mmtmmmt0mtmt2mmm01mmmttt01mmm01mmtmmt1m0mtmmt0mm1mmt01mmtmm0mmttt1m0mm01mmmt0mm0mmt0tmmmt0mmmttttmtmtm1mmttt1m0mmm1mmt1mm1m0mmttt1m0mm1m0mtmm1m0mttmmtmmt1m0mtmm1m0mmtttt1mm1mm01mmmt1m0mm1m0mmt1mtmmt1mmmtttttmmtmtttmmmmtt0mmtm0mmttmmmtttmmmtmmtttmmtmmmtttttmttm0tmtmmmmtmmttt0mmmmtmmttmmtmmttmmmtrrttttmtm1m0tm1mmt1mm13tm1mmm0mtm1mmtt1ttmmm0tttt1mmmmmmt013t123mmm0mm1m0mt3m2mmtttt1mmmmmm2t1mm2m1m0m3tmtt2mmmmmmt3mm130mtmtt1mmmmmmt13mmm13t3m2mm123tmtmmmm0mm2tm2m1m0mmm0tm13mmmt3m2mm3m2m01mmm1m0mtrtmmmmttt1mm1mmmmtt1mm1mmmtmmtt1mm1m0tmmm1ttmmmt0tmmtmmt0m1mmmttt1m0mm1m0mm0t1mmmttmm1mmtt1m0mm1mm01mmmtttmtm1mmttt1mm1mm1mmt1mm1mmttt1m0mm1m0mmt01mmm0m1mmtt1m0mm1mm1m0mtmmttttmmtmttmmmttm0mmt0mmmtttmmtmmtmmrtttmtm0mmttt0tmmm0mm0mmt0mm0mmttt01mmm01mmmt1m0mm1m0m0mmtt0mm01mmm01mmtmmttttmmmtt1tmm0tmmmtmmtm1mmttt1m0mm1m0mmt0mm1mmt1m0mm1m0mtmmttttmtmmtmmttm0mmtmmtttmmtmmtmmtttmtmtmmtttt1mm1m0m1mmmmtmmttmmtmmtttmmmtmmturtrtttmtm301tm2mmmtm3mm1m0mmtt3t1m0m3tmm2m1m0mmt1mt0mmmmt1m0mmt1m0mmmmmtt30mm1mm31m0mm1tmm0mmt30ttt1mmmmmtmm1tmm0tmmtmmttttt31m0mm1m0mm3mm3mm3mm3mm31mmmtttmtm31m0mtm3mmmtt31mt0m3tmm0tmmtm0mmt0mtt0mmmmmt1m0m31mmmt1mmm3mmtm3mmtt30mm1mm31mtmm1m0mmt31tmm0tmmm1tmm0tmmt3mmmttttt1m30mm0mm3mm3mm3mm3mm30mmmttttmmmttmmmtttmm2mmtm2mmtt2tm0mmtm0mmt20mm0mm0mmtt20mm0mm2mm20mm0mmrttttmtm31m0tmmt3mm3tmtmm1m0mtm3mm0mmtttt30mt3mt1m0m1mmmmt0m31mmmm1mmmm03mmmtt3t1mm0mm0mm30t1mmmm1tmm0mtmmtt31m0m3mm0mm30mmm301mmm1mmttt31m0mm1m0mm30tmmm0tmmmt30mm0mm30mm0mmt30tmmm0mm30mm0mmtttmtm1mtm0mmtttt31mm1mmm3mm30mm1mmt3t1mm1mmt1mmm31m0mm1mmttt31m0mm1m0mm31m0mm1m0mmt31m0mm1m0mm31mm0mmt31m0mm1mtmm31m0mm1m0mmttttmmttmmmttt2mmm2tmmmtm2mmttt2mmm2mmt2mm2mmttttmtt1mtm1m0mmtmmmttmmtmmttm1mmt1tmmmmtttmmtmmtmmrttttmmttm2mmt20mtm02mmmm0m2t2m0m1m0m2mmt2m0m2mmmt0mmmtt0tmmm20tmmtmm0mmt20tmmtmm0mtm0mm20mtm2mm0m1mmtt20tmmmt0mm0mmt20mm0mm20mm0mmtt0m2mm20mmm20mm0mmttttmtm0mmttmmtmmtt2tm0mm0mm20tmmtmt2mmmt0mm0mmt20mm0mm20mm0mmttt20mm0mm20mm0mtmmt20mm0mm20mm0mmtt20mm0mm20mm0mm20mtmmt0mmmtttmttmtmmtmmttm1tmmmt1mmmtttmmmtmmtttttzmmtustmmtmmttmmmmtt00mmmt00m0tmt0mmmmmmm0tmtmmmtt0ttm0mmtm00mmmtmm0t0t0mm0mmmt00mmmmtmmt0mm0tmmmttt0mtmmm0mmtmmttt0mm0mmtmmm"
theorem cC233 : scC23.run [] [qC2311, qC2312] tC233 nC233 = true := by decide +kernel

noncomputable def tC234 : Tr := srch% scC23 (root false 36) "trtttttmmttm0tm0tmmmmust0mmmttt0mtq0;mmmmttmmmstt0mttq1;mmmmtmmtmmtt00tt0mmmmtm0t0mmmtm0tmmmmmmtt0mm0t00tmmmm0t0mm00mmmmmt0t0t0mmmmmt0mmm0tmmmtt0t0tmmmt0mm0mmtmm0tt0mmmmtmmtt0mtmm0mmt0mm0mmttt0mm0mmt0mm0mmttmmmp0;trttttmtmmtt0tm0mtmtmmmuttmtmmmtmmmt0mm0mmttt0mm0m0mm0mttm0tmtmmm0mttmmtt0mmmmt0tmmm0mmttt0mtmm0mm0mmt0mm0mmttttttzmmtmtm0mmtt0trtmtmmmm0mmmt0mmt0mm0mmt0mm0tmmmttt0m0m0mm0m0mmrt0ttmmmtm1m0mm01mmmt1tmm0ttmmmtm1mm1m0mm0mmt0tmmm0mt0mm0mmttt0m0mm0mm0mmtt0mm0mm0mmtttttmtmtmtmmtmmttmttmtmr0mtmmmmtr0mtmmmmttmrmmmmtmmtttmtmtmmmtmmtttmmmmttmmmm"
theorem cC234 : scC23.run [nC233] [qC238, qC239] tC234 (root false 36) = true := by decide +kernel

end AK
