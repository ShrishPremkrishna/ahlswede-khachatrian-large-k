import Cert.TC050

/-! # The search tree of box C05, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC050 : Tr := tieT% scC05 3 0 "AmBmBCmCABCACBBAAmAmmmAmmmmmmmmmm"
noncomputable def fC050a : Tr × Tr := (tieT% scC05 3 1 "m", tieT% scC05 3 2 "m")
noncomputable def fC050b : Tr × Tr := (tieT% scC05 3 3 "m", tieT% scC05 3 4 "m")
noncomputable def fC050c : Tr × Tr := (tieT% scC05 3 5 "m", tieT% scC05 3 6 "m")
theorem rC050 : qC050.run scC05 [] aC050 [fC050a, fC050b, fC050c] = true := by decide +kernel

noncomputable def aC051 : Tr := tieT% scC05 1 0 "AmAAAAmAmAmmmmm"
noncomputable def fC051a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC051 : qC051.run scC05 [] aC051 [fC051a] = true := by decide +kernel

noncomputable def aC052 : Tr := tieT% scC05 3 0 "AmBmBCmCABCABCBAAmAmmmAmmmmmmmmmm"
noncomputable def fC052a : Tr × Tr := (tieT% scC05 3 1 "m", tieT% scC05 3 2 "m")
noncomputable def fC052b : Tr × Tr := (tieT% scC05 3 3 "m", tieT% scC05 3 4 "m")
noncomputable def fC052c : Tr × Tr := (tieT% scC05 3 5 "m", tieT% scC05 3 6 "m")
theorem rC052 : qC052.run scC05 [] aC052 [fC052a, fC052b, fC052c] = true := by decide +kernel

noncomputable def aC053 : Tr := tieT% scC05 3 0 "AmBmBCmCABCABCBAAmmmAmmmmmmmmmm"
noncomputable def fC053a : Tr × Tr := (tieT% scC05 3 1 "m", tieT% scC05 3 2 "m")
noncomputable def fC053b : Tr × Tr := (tieT% scC05 3 3 "m", tieT% scC05 3 4 "m")
noncomputable def fC053c : Tr × Tr := (tieT% scC05 3 5 "m", tieT% scC05 3 6 "m")
theorem rC053 : qC053.run scC05 [] aC053 [fC053a, fC053b, fC053c] = true := by decide +kernel

noncomputable def aC054 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC054a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC054 : qC054.run scC05 [] aC054 [fC054a] = true := by decide +kernel

noncomputable def aC055 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC055a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC055 : qC055.run scC05 [] aC055 [fC055a] = true := by decide +kernel

noncomputable def aC056 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC056a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC056 : qC056.run scC05 [] aC056 [fC056a] = true := by decide +kernel

noncomputable def aC057 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC057a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC057 : qC057.run scC05 [] aC057 [fC057a] = true := by decide +kernel

noncomputable def aC058 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC058a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC058 : qC058.run scC05 [] aC058 [fC058a] = true := by decide +kernel

noncomputable def aC059 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC059a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC059 : qC059.run scC05 [] aC059 [fC059a] = true := by decide +kernel

noncomputable def aC0510 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0510a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0510 : qC0510.run scC05 [] aC0510 [fC0510a] = true := by decide +kernel

noncomputable def aC0511 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0511a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0511 : qC0511.run scC05 [] aC0511 [fC0511a] = true := by decide +kernel

noncomputable def aC0512 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0512a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0512 : qC0512.run scC05 [] aC0512 [fC0512a] = true := by decide +kernel

noncomputable def aC0513 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0513a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0513 : qC0513.run scC05 [] aC0513 [fC0513a] = true := by decide +kernel

noncomputable def aC0514 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0514a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0514 : qC0514.run scC05 [] aC0514 [fC0514a] = true := by decide +kernel

noncomputable def aC0515 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0515a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0515 : qC0515.run scC05 [] aC0515 [fC0515a] = true := by decide +kernel

noncomputable def aC0516 : Tr := tieT% scC05 1 0 "Amm"
noncomputable def fC0516a : Tr × Tr := (tieT% scC05 1 1 "m", tieT% scC05 1 2 "m")
theorem rC0516 : qC0516.run scC05 [] aC0516 [fC0516a] = true := by decide +kernel

noncomputable def aC0517 : Tr := tieT% scC05 3 0 "AmBmBCmCABCABCBAAmmmAmmmmmmmmmm"
noncomputable def fC0517a : Tr × Tr := (tieT% scC05 3 1 "m", tieT% scC05 3 2 "m")
noncomputable def fC0517b : Tr × Tr := (tieT% scC05 3 3 "m", tieT% scC05 3 4 "m")
noncomputable def fC0517c : Tr × Tr := (tieT% scC05 3 5 "m", tieT% scC05 3 6 "m")
theorem rC0517 : qC0517.run scC05 [] aC0517 [fC0517a, fC0517b, fC0517c] = true := by decide +kernel

noncomputable def tC050 : Tr := srch% scC05 nC050 "ruttttttzmmtmmttttmm1mm0mmtt1m0mmmtm1mmtttt1tmm0m1mmt1m0m1mm1m0mm1mt0mtmmmtt1m0mm1mm1mmtt1mmmt1mm1mmtttt1mm1mmt1m0mm1m0mmt1tm1mm0tmmttmm1mmt1t1mm1mm0tm1mm1mm11mm0mt1mmmtt1tt1mmtt1mmmmm0t10mmmmttm1mmmt1m0mtmt1mmmmmtttttmtmttm1m01m0tm1tmttmmm0mtmtmmmm1tt0mmmmumttq0;mmmtttmmmmtttmmmttmmmtttt1mmmmt0mm1mmtt1mmmtmmttttmmt0mm1m0mmt0tm1mmmt1m0mm01mmmtt1t1mmmt0mm0mmt1m0mmmmutttttttzmmmtt11mmm1mmt11tmmm0tmmmmt1ttm1tmtmmmtt0mmm1mmtmtt0mmmmt11mtmmtm0mm1tm1mm1tmmmttt11mt0mm0mmt0mm1mm1tm0mmtmmt1tmmt1mmm1mmt1t1mmmtm1mm11mtm0mmt1mm1mmttt1t1mm01mmmt1m0mm0mm1t1m0mm1m0tmm0mm0tm1mm1tmmtmmt1t1tm0mm0tmm1mm1m0mmt101mmtmm0tmm0mm10mm0m1mmtt11m0mm0m1mmmmmtttttmtmt1tmtmm0tttmmmmt1mtm1mmt1mtt0mmmmm1mmttmmtmmtt1tmmmt1mm1mmt1tmmmmttt1tmmm11mmmt1tmm1tmmm1mmt1tmmm1tm1mmtmmttt1t0mm1mmt0mmm1t1mm01mmmt1mm01mmmt1t1mm1m0mmt10mmm10mm0mmtt11m0mm1m0mmmmmutttttttzmmtm1mmttm1tmtmmm1tmmtmmtt1tmmm1tmmmt1mm1mmtt1tm1mmtmm1t1mmmtmmt1t1mm1mmtm1mm1t1mm10mm0mmt1mm1mmttt1t0m1mm10mm0mmt0m1mm0m1mmt110mm0m1mm10mm0mmmmmtttttmttm1mmmttmmtmmttt1mm1mm1tmmmt1mm1mmttt1mm1mm1tmmmt1tmmtmm1t1mm1mmtmmttt1t0mm1mmt1mm0mmt110mmm1mmmmmttttttmtm0mtm0tm0mtm0mtm0mt0mt0mtm0mummm0tm0mummmummmummmt0mt0m0tmtm0mt0mtm0mummm0tm0mummmummmttm0mtm0mtm0mummmummmuzmmuzmmtt0t0mtm0mt0mtm0mtm0mtm0mt0mummmummm0tm0mt0mtm0m0mtmummm0tm0mtm0mummmummmuzmmt0mtmmmuzmmmmtt0m0mmt0m00tmt0mmmmmm0tmtmmtmmtt0t0mmmm0tmmmt0tmmm0mmttt0mm0mm0t0mm0mmtmmt00ttmmmtmmt0mm00mmm00ttmmtmmt0mmt0mmm0tmtmmtmmmttttttttt0q1;q1;mmmmmt0tmtmmmrsmttt0mtq2;2mm0mmmmtttmmmt1mmmsttttt02mmq3;0m2mm0m2mmmmmtmtm00mm2mmtmmtm0tm0tmttmmmmmtt0ttrtmm0mmm0mtt0mmmmmtmtmm0tmmmt0mm0mmtt0tmmtmm0ttmmtmmtmmt0ttmmmt0mm0mm0tmmttmmmttt00ttmmtm0mmmtm00mmm000tmtmmmtmt0mmm00tm0tmmmmtmmtr01tt0mm1mm0t1mmmmt0mtmm0tmmmtt0mm1mm01mmmt01tmmtmmm11mm0tmmtmmmr01t1m0mmt1m0mmmt0m1mmt1mmm0ttmm1mmtmm1t1mmt1m0mmm0t0mmt0mmmt1mm1mtm0mmmtt0mt0mtt00mmm0m0tm0mmm0m0mtt0tm0mmm0t0mt0mmmmt0tm0tmmmm0t0mtmmmtm00mtmtr0mm0mmmmtm0tmr0mm0mmmmt0mt0mt0mt0tr0mm0mmmmtmr0mm0mmm0mtr0mm0mmmmmmmt0mmmmmrutttttmmttm1mtmmmttt1mmmtmmtmtmmtttmmttmmmtttmm1mmtt1mm1mm1mmtttt1m0mm1m0tmmmtt1mm1mmmmmtttttmtmmttmtmmtmmtttm1mmttmmmtmmtttmmtmmttmmt1mm1mmttt1tmmtmmt0mmmmmtttttmttmmtm0mmtt00ttmtm0mmtt0m0mmmmmtmtm0mm0tm0m0mmmt0uttm1mmt1m0m0mmmtmtmmtmmtm0mmt0ttummmmmttmmm00mmmtt0tm0mmt0mm0mmt0mm0tmm0mmtt0tmmm0mm0tmmmttt0tm0mmm0t0mm0mmtmmt0tm0mm0mm00mmtmmtt00tmmmtmm00tm0mm0tmmm0tmmm0t0t0mtmmm0t0mmmmt0m0mmmt0t0mmmmt0t0mmmmmmutttttmtmmttmtmmtmmtttm0mmttmmmtmmtttmmtmmttmmt0mm0mmttt0t1mmtmmmt1m0mmmmmtttttmtmmtmmttmmtmmttmmttmmtmmtttt1mm1mmt1mmmmmttttttttttm0m0mtm0mtmm0tm0mtm0mmt0tm0mmt0tmmmm0mm0t0ttm0mmmmmmmmmttmmt0mmtt0t0mmmmmmtt0tmmmt0tmmm0mmtttmmm0mmttt0mmm0tm0mmtmmt0t0mmmm0tmt0m0mmmtmtmmmtrttttmtmmtttmmtm0mmtt0mm0m0mm0tmm0t0mmmtmmtttt0mm0mm0mmt0mmmt0mm0mmttt0tmmm0mtm0mmt0t0mmm0mm0t0mmmt0mmmtt0m0mtmmt0m0mmmmrtttttmtmmttttmm0mmmmtttmm1mmttmm0mmttt1m0mmmt1mm0mmttm0mm0mmttt01mmm01mmmt1m0mm01mmmtt0mtmm1m0mtmmmttttmtmmttt1mmmmttmmmttt1mmmtmmt1mm1mmttt1mm1m0mmt1mm01mmmtt1m0mm1m0mmmrtttttmmttmmmttmmtmmtttmmtmmt1mm1mmttt10mmm10mm0mmmmttttmtmmttmmtmmttm1mmtm1mmttt1tmmm10mm0mmmmtttttttmt0mtmrmmmrmm0mmt0t0trmq4;m0t0trmq5;m0t0rmq6;mt0trmq7;mrmq8;mmmmmt0tt0t0rmq9;mrmq9;m0rmq10;mmmmmmmmmt0t0t0t0rmmmtt0rmmmmmmmmmmmmmmmmtmmttmmmtmmttmmtmmmrtttttmmtt0tm0mmm0tmm0tmmmttmmmttmmtmmtttmm0mmttmm0tmmmttt0mmt0mmmmmrttttmttmmmttmmtmmtttmmtmmttmm01mmmttt0tmmm0mmmmttttmmttmmmttmmttmm1mmttt1m0mm1m0mmmmttttttmrmq11;tt0mt0mtm0mtm0m0mtmrmq12;m00mtmtm0tm0m0mtm0mtmrmmmrmq13;mrmq14;mrmq15;mmtmmtmtmmttmmmttmmt0mmmmtttttmtmrmrmtq16;mttmmmmtmttmmmttmmtmmttmtmmtmmmm"
theorem cC050 : scC05.run [] [qC050, qC051, qC052, qC053, qC054, qC055, qC056, qC057, qC058, qC059, qC0510, qC0511, qC0512, qC0513, qC0514, qC0515, qC0516] tC050 nC050 = true := by decide +kernel

noncomputable def tC051 : Tr := srch% scC05 (root true 36) "tp0;m"
theorem cC051 : scC05.run [nC050] [] tC051 (root true 36) = true := by decide +kernel

noncomputable def tC052 : Tr := srch% scC05 (root false 36) "trttttmmttmmtm0mmtt0tmmtmtmmt0mm00mmmt0mtmm0tmmmuttttmmt1mm1mmtt1mm1mmt1m0mm1mmttt1mtm0mm1tmm0mmt1m0mtmmtttt1mmmmmmmttttmmtmmttm1mmt01mmm1mmttt1mm1m0mmt1m0mmtttt1mmmmmmmtt0ttm0mmtm0t0t0mmmmmmtmtmmt0t0mmt0mmmtmt0mmmmmtttttmtmmttm0tm0tm0tmmmmmrsttttt02mmq0;mmmmmtmtm01mmmtmmmmttt0mm0mmt0mtmm0t0mmmtmmt0tmmtmm0mmttt0mm0mm0tm0tmmmmt0ttt0mmmmmt0mm0mm0tmmttmm0mmrttt01tmmtmmtmm01tm1mmtm1mmtmmt01t01mmm0mmtm0mmtmm01t1m0mmt0mmmt0mmtmmt1mm01mmmtt0mt0mm0mmt0m0mmmmttt1tmm0mm01tmmtmmtmmt1tm1m0mm0tmmtmm01t1m0mmt1mmmt0mmt0mmmt1mm1mtmmtt0m1m0mmt1m0m1m0mmmmttt0t0mm0mmtm0mmtt00mmmmmmmrtttttmmtttmmm0tmtt0mmmmmtt0mtmm0mmt0mm0mmttt0mm0mmt0mm0mmt0tmmtmm0t0mm0mmtmtmmttt0mtm0mmttt0mmmmmmmtttttmtmmttmt0mmmmtt0tmtmmtmm0mtmmtmmtttm0mmt0mm0mmt0tmmm0tmt0mmmtmmttt0mt0mm0mmttt0m0mmmmmmmtttttmmttmmr0mttm0mmt0tmmmmmmttmmmrtttm0mm0mmt0mtmtmmmtttmmt0mm0mmt0mtmmmtttmmmmmm"
theorem cC052 : scC05.run [] [qC0517] tC052 (root false 36) = true := by decide +kernel

end AK
