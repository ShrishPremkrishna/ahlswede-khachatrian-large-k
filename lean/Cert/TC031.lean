import Cert.TC030

/-! # The search tree of box C03, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC030 : Tr := tieT% scC03 3 0 "Amm"
noncomputable def fC030a : Tr × Tr := (tieT% scC03 3 1 "m", tieT% scC03 3 2 "m")
noncomputable def fC030b : Tr × Tr := (tieT% scC03 3 3 "m", tieT% scC03 3 4 "m")
noncomputable def fC030c : Tr × Tr := (tieT% scC03 3 5 "m", tieT% scC03 3 6 "m")
theorem rC030 : qC030.run scC03 [] aC030 [fC030a, fC030b, fC030c] = true := by decide +kernel

noncomputable def aC031 : Tr := tieT% scC03 3 0 "Amm"
noncomputable def fC031a : Tr × Tr := (tieT% scC03 3 1 "m", tieT% scC03 3 2 "m")
noncomputable def fC031b : Tr × Tr := (tieT% scC03 3 3 "m", tieT% scC03 3 4 "m")
noncomputable def fC031c : Tr × Tr := (tieT% scC03 3 5 "m", tieT% scC03 3 6 "m")
theorem rC031 : qC031.run scC03 [] aC031 [fC031a, fC031b, fC031c] = true := by decide +kernel

noncomputable def aC032 : Tr := tieT% scC03 3 0 "Amm"
noncomputable def fC032a : Tr × Tr := (tieT% scC03 3 1 "m", tieT% scC03 3 2 "m")
noncomputable def fC032b : Tr × Tr := (tieT% scC03 3 3 "m", tieT% scC03 3 4 "m")
noncomputable def fC032c : Tr × Tr := (tieT% scC03 3 5 "m", tieT% scC03 3 6 "m")
theorem rC032 : qC032.run scC03 [] aC032 [fC032a, fC032b, fC032c] = true := by decide +kernel

noncomputable def aC033 : Tr := tieT% scC03 3 0 "Amm"
noncomputable def fC033a : Tr × Tr := (tieT% scC03 3 1 "m", tieT% scC03 3 2 "m")
noncomputable def fC033b : Tr × Tr := (tieT% scC03 3 3 "m", tieT% scC03 3 4 "m")
noncomputable def fC033c : Tr × Tr := (tieT% scC03 3 5 "m", tieT% scC03 3 6 "m")
theorem rC033 : qC033.run scC03 [] aC033 [fC033a, fC033b, fC033c] = true := by decide +kernel

noncomputable def aC034 : Tr := tieT% scC03 3 0 "Amm"
noncomputable def fC034a : Tr × Tr := (tieT% scC03 3 1 "m", tieT% scC03 3 2 "m")
noncomputable def fC034b : Tr × Tr := (tieT% scC03 3 3 "m", tieT% scC03 3 4 "m")
noncomputable def fC034c : Tr × Tr := (tieT% scC03 3 5 "m", tieT% scC03 3 6 "m")
theorem rC034 : qC034.run scC03 [] aC034 [fC034a, fC034b, fC034c] = true := by decide +kernel

noncomputable def aC035 : Tr := tieT% scC03 1 0 "AmAAAAmAmmmmm"
noncomputable def fC035a : Tr × Tr := (tieT% scC03 1 1 "m", tieT% scC03 1 2 "m")
theorem rC035 : qC035.run scC03 [] aC035 [fC035a] = true := by decide +kernel

noncomputable def aC036 : Tr := tieT% scC03 3 0 "Amm"
noncomputable def fC036a : Tr × Tr := (tieT% scC03 3 1 "m", tieT% scC03 3 2 "m")
noncomputable def fC036b : Tr × Tr := (tieT% scC03 3 3 "m", tieT% scC03 3 4 "m")
noncomputable def fC036c : Tr × Tr := (tieT% scC03 3 5 "m", tieT% scC03 3 6 "m")
theorem rC036 : qC036.run scC03 [] aC036 [fC036a, fC036b, fC036c] = true := by decide +kernel

noncomputable def tC030 : Tr := srch% scC03 (root true 36) "truttttttzmmtmmtttmmmttmmmttttm1mmt1mm01mmmt1m0mtmm1m0mtmmtt1mmt1mmmt1mm0mmtttt1mm0mm1mmt1mmtmmtttmm1mmmtttttmtmt1mtm0mm1m0tmmttm11m0mm0m1m0mm1m0tttmmmmtumtq0;mmt1m0mumtq1;mmmttmmmttmmtmmtttmmtmmtt1mmtmmt1mmmtttt1mmmmtmmtttmmtmtmmmtttttmutzmmtt0mt0mtm0mt0m0tmtm0mtm0tm0mummmummmttm0mtm0mtm0mummmummmuzmmuzmmtuzmmmtmmtt0mm0mtm00mmmtumttm1mmm0mttttttt00mmmmmmmmmmmtt0tmmtmm0t0mmmttmmmt0t0mm0mmtm0mm0t0mmmttmmmttt00mm0mm0t0mmtm0mm0tmmm0t0tm0mtmtmmttmmtmm0mt0t0mmmtmmt0mmmttm0m0mm0tmt0m0m0mtmtt0mm0tmm0tt0mm0ummmummmt0mummmmmmmtmtmmt0t0tmmtm0mtmm0tmmtmmt0tmmt0mmm0ttmmmmt0t0mmmt0m0mmm0mmttt00mm0mm0tm0mmtmmt00tmmmt0mm0mmmmrtttttmtm0t1tmtmmm1mmttm1mm0t1mmmt1tm0mtmm0mtm1tmtm011mmm1mm0mtmtm11mm0m1mm0mtumtq2;mmtttt1mummmmmmmtttt1mmmmmmtt0mm0mmtt1mm1mm010mmmmttt0mm01mmm0t1tmmm1mmtmmt0t1mm1mmtm1mm1tmmt0mtmm0mmttt01mmtmm01mmmt01mmm01mmmtt1m0mtmm1m0mmmtttttmttm1mmt1m0m1m0mtm1m0mtmtm1mm1m0mt1t1mmm0mt1tm1mm0mt1m0m1mm1tm1mm0mt1m0m1mm11m0mtm1mm0mt1m0m1m0mtm1m0mtmummm11m0mtm1m0mtmummm0mt11m0mtmummm0m1tummmummm0tmummmtummmummmummm1t0m1mm1m0mt0m0mtm0mtm1mm1m0m1ttt1mmmmm0tmmummm0tm10m10mtm0m1t0m1t0m1tmummmm01tmummmm1tummmummmtummmummmtm10mtmummmmtt0m10mummm0m1ummmummmmmtmtmmmmutq3;mmmuttq4;mmmmttttt1m0m1mtmmmmmmtm1mmttmmttmm1mmttt1mm1mmt1mm1m0mmt1tmm0tmmtmtmm01tmmtmmtmmttt1m0mtmm1m0mmt1mm1m0mmtt1m0mm1m0mmmttttttttt0q5;q5;mmmmmtmmttmmtmmtt0tmmmtm0mmtt0tmmmmmttt0mmt0mmmmmrtttttmtmmtt0mm0mtmttmmm0tmt0mmmtm0tmmmttt0mtmm00mmm0tt0mmm0mtmmtm0mmt0t0mmmt0mm0mmt0mm0mmttt0tmmtmm00mmtmmt0tmm0mm0m0mmttt0mt0mmm0mm0mm0tmmmtttt0mm0m0mmtt0m0mmmmmmtttttttttm0mt0mtmmm0t0tmmmmmmmmttmtm0m0mmtm0tmmtmtm0mmttt0m0mmtmm0mmt0tmmm0mtmmtttt0mmm0mmt0mm0mtmmtt0mmm0mmtt0mtmtmmmmtrttttmmtttmmmtmmttt0m0mmm0tmmmt0mm0mmttt0mm0mmt0mm0mmtt0mm0mmmtttttttmtm0mtmmt0tmmmmmtmmttmmt0mmmtttmmmt0mm0mmtttmmtmmtmmrtttttmmtmtmmttmmtmmtttmm0tmmmttmmmtttmmmmttttttmtm0mmtmmtmmttmmmttmtmmttmmmtttmmmmttttmttmmtmmttmmmttmmtmmmmm"
theorem cC030 : scC03.run [] [qC030, qC031, qC032, qC033, qC034, qC035] tC030 (root true 36) = true := by decide +kernel

noncomputable def tC031 : Tr := srch% scC03 (root false 36) "trttttmmtmmttt0mm00mmm0tmmtmmt0tm0mmm0ttmmmtmmtttt0mm0mm0mmt0mm0ttmmmmtt0mmmmutttttmtmt0tm11tm0mm0mtm1mmmtm01tm1mmmtm0mmuttq0;mmmmtttttt0mmmmmmmmttmmtmmttmtmmttmmtmmttttm1mmmtmmtmmtttmtmmttmmtmmttttmmmmtmmtttttmtmtmmtmt00tmmuttmmmmmtmt00ummmtmt00ummmtmttmmmmmmmmtt0mmt0mmmtm0mmttm0mmt0t0mm0tmmmtm0mmtt00m0m0mmmmmttt0mm0mmt0mmmmtttttmtmmtmtmmttttrmttttt0m0mmmmmmmmmmttmmmmttmtmttmmmtmmtttmmmmm"
theorem cC031 : scC03.run [] [qC036] tC031 (root false 36) = true := by decide +kernel

end AK
