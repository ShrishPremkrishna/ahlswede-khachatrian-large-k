import Cert.TC270

/-! # The search tree of box C27, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC270 : Tr := tieT% scC27 3 0 "Amm"
noncomputable def fC270a : Tr × Tr := (tieT% scC27 3 1 "m", tieT% scC27 3 2 "m")
noncomputable def fC270b : Tr × Tr := (tieT% scC27 3 3 "m", tieT% scC27 3 4 "m")
noncomputable def fC270c : Tr × Tr := (tieT% scC27 3 5 "m", tieT% scC27 3 6 "m")
theorem rC270 : qC270.run scC27 [] aC270 [fC270a, fC270b, fC270c] = true := by decide +kernel

noncomputable def aC271 : Tr := tieT% scC27 3 0 "Amm"
noncomputable def fC271a : Tr × Tr := (tieT% scC27 3 1 "m", tieT% scC27 3 2 "m")
noncomputable def fC271b : Tr × Tr := (tieT% scC27 3 3 "m", tieT% scC27 3 4 "m")
noncomputable def fC271c : Tr × Tr := (tieT% scC27 3 5 "m", tieT% scC27 3 6 "m")
theorem rC271 : qC271.run scC27 [] aC271 [fC271a, fC271b, fC271c] = true := by decide +kernel

noncomputable def aC272 : Tr := tieT% scC27 3 0 "Amm"
noncomputable def fC272a : Tr × Tr := (tieT% scC27 3 1 "m", tieT% scC27 3 2 "m")
noncomputable def fC272b : Tr × Tr := (tieT% scC27 3 3 "m", tieT% scC27 3 4 "m")
noncomputable def fC272c : Tr × Tr := (tieT% scC27 3 5 "m", tieT% scC27 3 6 "m")
theorem rC272 : qC272.run scC27 [] aC272 [fC272a, fC272b, fC272c] = true := by decide +kernel

noncomputable def aC273 : Tr := tieT% scC27 1 0 "AmAAAAmmmmm"
noncomputable def fC273a : Tr × Tr := (tieT% scC27 1 1 "m", tieT% scC27 1 2 "m")
theorem rC273 : qC273.run scC27 [] aC273 [fC273a] = true := by decide +kernel

noncomputable def aC274 : Tr := tieT% scC27 3 0 "Amm"
noncomputable def fC274a : Tr × Tr := (tieT% scC27 3 1 "m", tieT% scC27 3 2 "m")
noncomputable def fC274b : Tr × Tr := (tieT% scC27 3 3 "m", tieT% scC27 3 4 "m")
noncomputable def fC274c : Tr × Tr := (tieT% scC27 3 5 "m", tieT% scC27 3 6 "m")
theorem rC274 : qC274.run scC27 [] aC274 [fC274a, fC274b, fC274c] = true := by decide +kernel

noncomputable def aC275 : Tr := tieT% scC27 3 0 "Amm"
noncomputable def fC275a : Tr × Tr := (tieT% scC27 3 1 "m", tieT% scC27 3 2 "m")
noncomputable def fC275b : Tr × Tr := (tieT% scC27 3 3 "m", tieT% scC27 3 4 "m")
noncomputable def fC275c : Tr × Tr := (tieT% scC27 3 5 "m", tieT% scC27 3 6 "m")
theorem rC275 : qC275.run scC27 [] aC275 [fC275a, fC275b, fC275c] = true := by decide +kernel

noncomputable def aC276 : Tr := tieT% scC27 3 0 "Amm"
noncomputable def fC276a : Tr × Tr := (tieT% scC27 3 1 "m", tieT% scC27 3 2 "m")
noncomputable def fC276b : Tr × Tr := (tieT% scC27 3 3 "m", tieT% scC27 3 4 "m")
noncomputable def fC276c : Tr × Tr := (tieT% scC27 3 5 "m", tieT% scC27 3 6 "m")
theorem rC276 : qC276.run scC27 [] aC276 [fC276a, fC276b, fC276c] = true := by decide +kernel

noncomputable def tC270 : Tr := srch% scC27 (root true 36) "trrutttmttt2mmmmtm2mmttt2m0mmt2mmmtm2mmtt02mmm2m1mmt2m1m0mm2m0mmtttt2m1m0mm2tmm1tmm0mmt2m1m0m2mmmmtmmtttmttmmmtttmmtmmtt2mm2mmt0mmt2mm2mmtttt2m1mm2m1mmt2m1m0mmmmmtttttmttm1mmtmmtmtm1mmtt1tm1mm0tmmmt11m0mm010mmmm1mmt1m0mm1tm1mm0tmmtmmtt1t1mtmmt1m0mm1m0mmt00tmmtmm1mm0t10mmm1mmt1mm1mm1tt1mm1m0mm1tmm0mm0t01mmm10mm0mmt1mm1m0mmt1t1ttmm1tmmm0tm0mmtmm1t1m0mm1mm0t10mmm10mm0mtmmt1mm1mm0t10mm0mm10t1mm1mmt0mm0mmt0mm01mmmt1tmm0mm1tmm0tmmmt11m0mt1m0tm1mmmt1m0mm1m0m1tmmm00m10t1mmtmmtm1mmt10mmm10mmmt11mm01mmm11tmmm0mm1mmttt1mmmt1mmtmmmtttttmttm1mm1t0tmmtmtmmm0ttmt0mmmmtt1mm1tm1mm0m1mm1tmm0ttmmmrmtt0mq0;mmmttttt1mmmmmm1mmtt1tm1mm0tmtmmm1t1mmm0t1mmmtmt1mm1tmm0m1mmtt1m0m1m0mm1mm1m0mmtt1tt1mm1mm1mtmmt0tm1mmtmm0t1mm1mmt1mmmt1tt1mmm1mm0ttmmm1m0mm11mtmm01mm1m0mmt1t1m0mm1tmm0mm0t01mmm10mm0mmt01mmm1mm01t0mmtt1m0mmmmt0m1mmtt10mm0mmmmt01mmm1tmm0mtmmttt1m0mt1t1mmm0tmmtmm0mtmtmmm1mmttmmmtttttt00mmmmmt00mmm0mmt0t0mm00tmtmmmmtmtm0mmt0t0mmmttmmm00mmmtt0t00mmm0t0tmmm0mmtmt0mmmt0mm0tmmtmm0t0tm0mmm0t0mm0mmt0mm0mmt0mm0tm0mmmtttt0000mmm0mm00mm0mmmmmmttmmmutttttmtmt0tm11mmmtm1mm0tt1mmmmrmtt0mq1;mmmttmmmtttmmtm01mmtmmtt1mmmmttttmm1mmt1tmm0mm1m0mmtt1mm1m0mmt1m0mm1t1mmm0mtmmtttt1t1mmm0tmm1mm1m0mtmmmmmtttttmtmtt1mm11mm0m1mm1tt1mmmm0tmmuttq2;mmmmttttt1mtmmmmmmmttmtm1m0mmtt1m0m1mtmmmmtttmtmmt1m0mm1mmtt1mm1mtmmt1m0mm1m0mmtttt1tmm0mtmm1m0mmmmmttttttttt0mq3;mmmmmtmt0utt1mmmmtt1mmmmmmmttm0tmmmt0t0tmmm0tmm0mmmtt00m0mmmmmtt0t0mm0mmtmtmm0t0tmtmmtmtmm0tmmttm0t0mmmmt0m0ttmmmmmt0mm0tmmmt0t00tmtmtmmt0mmmtm0mm0t0mmm0m0mmt0tmmm0tmmmtt00m0mtmmmmmttmmmtrtttttmmmttm0mmmtt0mm0t0mmmtm0mmtt0m0mtmtmm0mm0tm0mm0mmttt00tmmt0mmtmm0ttm0mm0mmtm0mm0t0mm00mmtmmt00t0mmmmt0mmm0mtm0ttmmmm0t0mtmmmttt0m0mmm0mm0tmtmmt0mmtmmttt0m0mtm0mmmmmttttmmttm0mtm0mmmtt0mm0mtm0mt0mmmtt0m0mmm0mmttt0mt0mm0mm00mmtm0mmt00mmtt0mmm0mm0m0tmtmmmttt0m0mmmmmrtttttmmmttmmmtttmm0mmt0tmmtmm0tmmtmmttt0mt0mmmmmmttttmmttmmmtttmmmt0mm0mmttt0mmmmmttttmmtmmttmtmmttmmmtmmttmmmm"
theorem cC270 : scC27.run [] [qC270, qC271, qC272, qC273] tC270 (root true 36) = true := by decide +kernel

noncomputable def tC271 : Tr := srch% scC27 (root false 36) "trutttttmtmt1tm01mmm0mtm1mm1tt1m0m1m0mtmmmm0ttmmmrmttt0mq0;mmmmttmmmtttmmt1mm1tmt1mmm0mtmtm1mmtt1m0mt1mmmmmtttm1mmtt1mm1m0mm1m0mmtt1mm1m0mmt1tmm0tmmm1tmm01mmt1mmmtttt1t1mmm0t0mmmt1mm1mm1m0mtm1mmmmmtttttmtmt1tm1mmtm0m1mmuttq1;mmmmttttt1mt0mmmmmmmmttmtm1m0mmtt1m0mt1mmmmmtttm1mmt1m0mm1mmtt1mm1mmt1mtmm1m0mmtttt1m0mtmm0mmmmmtttttmmtmtmmttm0tmmmt0t0mm0mtm00mmmm0tt0mmmmmtt0ttmm00mmtmmtmmt000mtmtmmt0mm0mtmm0mm00m0tmmttmt0mmmtmm0tmt00mmmmmt0t0tmmtm0mm0tmmtmmt0tmmmmtt00mtmtmm0mmmmtmmutttttmtmt1tm1mm0mtm1mmuttq2;mmmmttttt0mmmmmmmttmtm1mtmmtt1m0mt0mmmmmtttm0mmt01mmm1mmtt1mm1mmt0tmmm01mmmtttt1m0mtmm1m0mmmmmttttmtmmttmmmtttmmtmmtt1mm1mtmmt1m0mm1m0mmtttt1m0mm1m0mtmtmmmmtmmtttttzmttm000mmmmtutt11mmmmmmmmttm00mmtmmt00tmmtmttmm00mmmtm0mmt0t0m0tmmmmtmm0mmttt00mmm0tm00mmm0mmt000mtmm0tmtmmtmm0tmtm0mmtmm00ttmmtmmt0mmtmm0t0m0mmtmm0tmmtmtmmt0t0tmmttmmm0t0mtmmmt0mm00t0mmmtmttm0mmt0mt0mmmmtmtm0tm0t0mmmmmt0ttmmtm0tm00mtmtm00mtmt0ummmmummmmmmtmtmm0tt0ummm0tm00ttm0ummmm00tummmttummmummmtummmmmmmmm0t0mt0t0mt0t0mummmmummm0mt0mummmmmummm0mt0mt0t0mummmm0ummmm0m0mmmmm0ummmtmmttm0tm00m0mmmmummmttu11mm10mmm11mm1mmmmmttmmmtrttttmmtmmtt0mm0tmmtmmtt0mmm0mmtt0ttmmmttmm0mmt0tmtmmtt0mmmm0m0mmttt0m0mmmmmtttttzmmttm0m0mmmtt0mm0tmm0mmt0mt0mmm0m0mmtt0ttm0mmtm0mtmmt0mtmm0mtmmt00mtmtmmtm0mm0m0tmmmttt0m0mmmmmrttttmmttmmmtttmmmt0mm0mmttt0mmmmmttttmmtttmmmtmmtttmmtmm0tmtmmtmmttt0mtmmmmmttttmmtmmttmmttmmmtmmttmmmm"
theorem cC271 : scC27.run [] [qC274, qC275, qC276] tC271 (root false 36) = true := by decide +kernel

end AK
