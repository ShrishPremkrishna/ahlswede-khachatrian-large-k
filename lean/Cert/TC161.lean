import Cert.TC160

/-! # The search tree of box C16, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC160 : Tr := tieT% scC16 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmAAmmmmmmCABCABCAAmBAmmmACmmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC160a : Tr × Tr := (tieT% scC16 3 1 "m", tieT% scC16 3 2 "BmBmm")
noncomputable def fC160b : Tr × Tr := (tieT% scC16 3 3 "m", tieT% scC16 3 4 "m")
noncomputable def fC160c : Tr × Tr := (tieT% scC16 3 5 "m", tieT% scC16 3 6 "m")
theorem rC160 : qC160.run scC16 [] aC160 [fC160a, fC160b, fC160c] = true := by decide +kernel

noncomputable def aC161 : Tr := tieT% scC16 3 0 "AmBmBCmCABCABCAAmBAmmmABmmmmmmmmmmm"
noncomputable def fC161a : Tr × Tr := (tieT% scC16 3 1 "m", tieT% scC16 3 2 "m")
noncomputable def fC161b : Tr × Tr := (tieT% scC16 3 3 "m", tieT% scC16 3 4 "m")
noncomputable def fC161c : Tr × Tr := (tieT% scC16 3 5 "m", tieT% scC16 3 6 "m")
theorem rC161 : qC161.run scC16 [] aC161 [fC161a, fC161b, fC161c] = true := by decide +kernel

noncomputable def aC162 : Tr := tieT% scC16 2 0 "Amm"
noncomputable def fC162a : Tr × Tr := (tieT% scC16 2 1 "m", tieT% scC16 2 2 "m")
noncomputable def fC162b : Tr × Tr := (tieT% scC16 2 3 "m", tieT% scC16 2 4 "m")
theorem rC162 : qC162.run scC16 [] aC162 [fC162a, fC162b] = true := by decide +kernel

noncomputable def aC163 : Tr := tieT% scC16 3 0 "AmBmBCmCABCABCAAmBAmmmABmmmmmmmmmmm"
noncomputable def fC163a : Tr × Tr := (tieT% scC16 3 1 "m", tieT% scC16 3 2 "m")
noncomputable def fC163b : Tr × Tr := (tieT% scC16 3 3 "m", tieT% scC16 3 4 "m")
noncomputable def fC163c : Tr × Tr := (tieT% scC16 3 5 "m", tieT% scC16 3 6 "m")
theorem rC163 : qC163.run scC16 [] aC163 [fC163a, fC163b, fC163c] = true := by decide +kernel

noncomputable def aC164 : Tr := tieT% scC16 1 0 "AmAAAAmAmmmmm"
noncomputable def fC164a : Tr × Tr := (tieT% scC16 1 1 "m", tieT% scC16 1 2 "m")
theorem rC164 : qC164.run scC16 [] aC164 [fC164a] = true := by decide +kernel

noncomputable def aC165 : Tr := tieT% scC16 2 0 "Amm"
noncomputable def fC165a : Tr × Tr := (tieT% scC16 2 1 "m", tieT% scC16 2 2 "m")
noncomputable def fC165b : Tr × Tr := (tieT% scC16 2 3 "m", tieT% scC16 2 4 "m")
theorem rC165 : qC165.run scC16 [] aC165 [fC165a, fC165b] = true := by decide +kernel

noncomputable def aC166 : Tr := tieT% scC16 3 0 "AmBmBCmCABCABCAAmBAmmmABmmmmmmmmmmm"
noncomputable def fC166a : Tr × Tr := (tieT% scC16 3 1 "m", tieT% scC16 3 2 "m")
noncomputable def fC166b : Tr × Tr := (tieT% scC16 3 3 "m", tieT% scC16 3 4 "m")
noncomputable def fC166c : Tr × Tr := (tieT% scC16 3 5 "m", tieT% scC16 3 6 "m")
theorem rC166 : qC166.run scC16 [] aC166 [fC166a, fC166b, fC166c] = true := by decide +kernel

noncomputable def aC167 : Tr := tieT% scC16 2 0 "Amm"
noncomputable def fC167a : Tr × Tr := (tieT% scC16 2 1 "m", tieT% scC16 2 2 "m")
noncomputable def fC167b : Tr × Tr := (tieT% scC16 2 3 "m", tieT% scC16 2 4 "m")
theorem rC167 : qC167.run scC16 [] aC167 [fC167a, fC167b] = true := by decide +kernel

noncomputable def aC168 : Tr := tieT% scC16 3 0 "AmBmBCmCABCABCAAmBAmmmABmmmmmBmAmmmmmmm"
noncomputable def fC168a : Tr × Tr := (tieT% scC16 3 1 "m", tieT% scC16 3 2 "m")
noncomputable def fC168b : Tr × Tr := (tieT% scC16 3 3 "m", tieT% scC16 3 4 "m")
noncomputable def fC168c : Tr × Tr := (tieT% scC16 3 5 "m", tieT% scC16 3 6 "m")
theorem rC168 : qC168.run scC16 [] aC168 [fC168a, fC168b, fC168c] = true := by decide +kernel

noncomputable def aC169 : Tr := tieT% scC16 3 0 "AmBmBCmCABCABCAAmCAmmmABmmmmmmmmmmm"
noncomputable def fC169a : Tr × Tr := (tieT% scC16 3 1 "m", tieT% scC16 3 2 "m")
noncomputable def fC169b : Tr × Tr := (tieT% scC16 3 3 "m", tieT% scC16 3 4 "m")
noncomputable def fC169c : Tr × Tr := (tieT% scC16 3 5 "m", tieT% scC16 3 6 "m")
theorem rC169 : qC169.run scC16 [] aC169 [fC169a, fC169b, fC169c] = true := by decide +kernel

noncomputable def tC160 : Tr := srch% scC16 nC160 "rtssttsttttttz02mzz2m1mz2m1m0mz2m1m0mm2tmm1m0mmt12tm3mmm0mm2312mm0mm2mm1t1mm13mm03mmm03mmtm3m2mmttmt2mm23mm1tmm0mmt2t30mmm3mm1t03mmmm0t0tmmmmtm3mmtt23mm1m0mm022mm1mmm23mm1m03mmmtttm1mmt1t2m1mmtmm0mt1mmm1m0mmt1t2mm21mmtmm0t0mm2mmtmtmm1t21mm1mm21m0mm1m0mm00t2mm2mmtmmt1mm2mmtt120t12mm2tmmmmt2mm21mmtm1mmt1m0mm1m0mm00t20mm1mmm2tm0mmt1mm11mmmt2m1m0mm2t1mmm1m0tmmm1t2t1m0m21mmm1mmt1m0m21mmm0mm21m0mm01mmm0tt20m0mm10mm0mm02mmm10mmmt2tm2mm1t1mmm0mm2t2mm2m1mm11mm0mmt121tmm0tmmt2mm2mm1m0mtm2mm020mtmm10mm0mm2tmm1mt0mm0mm121tmm0tmmtm21mmm1m0mm0t02mm2m1mm02mm12mmm2t2mm2mm1tmm0tmmmtt1t21m0m2t1mm1mmtmm1m0mm21m0mm1m0mm0t02mm2tmm1mm20mm0mmt2tmm1m0mtmm2tm2mm1tmm0mtmm1t21m0mm1m0mm21m0mm0mm0t02mm2mm20mm1mmt2tt2mmmm1m0tmmmt2m1m0mm1mmt01t21m0mm1m0mm21mm0mmt20mm0mm12mmmt2m1m0mm2m1m0mm121mtmm1m0mm002mmt2mmm2m0t1mmmtmmtttt1mm1mm1ttm21mm01mmmt21m0mm1m0mm21m0mmt1mm1mmtm0t0mm2mmttm2mm120mmtmtmm02mmtm2mmtt1t21mm1mm21m0m2mm0mmt02mm2m1m0mt2mm0mm00m2mm2m1mm12tt1m0mm1mm1mmtt1mmm1mm0t0mt2mmm1mmt2tmm1m0mm2tmm1m0mm1t21tmm0mtmm0mm21tmm0mtm2mm1m0mmt002mm2m1mm2m1m0mm0120mmm0mm2tmm1m0mmtt1t21m0m2mm1m0mm21m0mm1mm0t20mm1m0mm2m1mmt2m1m0mmt2m1m0mm2m1mm1t21m0mm1m0mm21mm1mm0t2m1mm2m0mm2tmmt1mm1m0mmt12t1mm1mm1mtmm0t2m1mm2mm2tmm1mtm0mm121mm1mm02mtmm2m1m0mmtttttmt0mm0mmtt0m1mmm01tm0mmm1mmtt010m1mt0mmm0tmtmmtmtmm01tmtmmmm010mmmm01t0mm0tmm1mmtmt0mmmt1mm1mmtt0t10mt1mmm0mm01mm1tmmmt01mmm1mm010mm0mm1mm0t10tmmm0mm1t0mmmmt1mmtmmtt0t10mmm1mmt1mmm01tmmmtmmt01mmtmm01mmmutttmtmtmtm2m1mmttt2m1m0tmmmttt2m0mmmmmtm2mmtt2mmm0mmttttmmt2mmmtmmttmmtmmtttttttq0;mmmmtmmtttt2mm2m0mmttt2m1m0mmmmmmtmmtttmtmmmtmmttttmt0tm1m0t1mmmtm1m0tmmmtm1mmt0tt10mm0m1mt0mmm1mmm1tmm0t1m0tm1m0mmmt0t1m1mtmmm1mmtt1mmmmtmtm0mm01mmt1m0mmmtt0mm01mmm0t10mmm01mtm1mm11mmm1mmtt00tt1m10mmm1mm1m1mmt1m1tmm0mtmm1t1mm1mmtmtmmt01mmm1tm1mm0tm01mmmm01t01m0mmtmm0m1mmt01tmm0mm10mmtm0t1mmmm0mtmmt1t01mmmtt1mmmm00tmmt1tmmmt1tmmmmtmttmmm1m010mmtmmmt01t0m10mtmmm0mmt0mmmt11m0mm01mm1m0mm011m0mmtm1mmm010tmmtmm0mtmm1tt1mmmmtt0mmmmtt0t10mtmmt0mmm10mtmm0mmt01mmm1tmmtmm01t0mmmtmmt1mm0mmt0t1mm1mmt1mm1mm01mmt1mmmttttmtmmtt0m0mtmm0tmmt0tt0m0mmmmm0mt0mm0mmt0m0mt0mtmmtmm0mmttt0mm0m0mm0tmmt0mmtmmt0mm0mmtt0mm0mmtmmtt0tmmttmmmt0mmmtt0mmmmtrttrmttttttt12mm0mq1;2m01mm2m0mm2m01mm1mm02mmm1mmmmtm1mmttmttm01mtm1m0tmtmmmmt1mt0mmmmttmmt0mm01tmmmmrtttm01mmm1t2tm2mmm2mm0t2mmmttm1mm1t2mmmtm0mmtt12tm1mmm0mm2t2m0mm0mm11mm0tmmt1mmm2tttt1mmmmmmt1ttmmm0ttmmmtmm1m0mmttt1mm1mm1tmm0mtmt1mm1m0mtmtmmtt1mm1mm12mm0mmtt0t1mm1tmmmm1tmtmm0mtm1mmttt1m0mm0mm01mmm01tmmmmttt01t0mm0mmtmmtmtmm01t0mmmtmm0mmt010mmmtmm01tmmmmt1tmm0mtmm01mmmrttttttttt02m1q2;mq3;2m1m0m2mm2m1mm2mmmmmt0mm02mtmmmtt02mmtt02mmm0mmtt0m0mmmm01mmmt02mmm02m1mmmtt0t2m1tmmm12mmmtmm02tmmtmmmt02tmmtmmm02mmmtrttmtt03tm0mm2tm0mm1mmm0t3mmmt0tmmm0mmttt3m2m0mm3mm0mm0mmtt03mmm03m1mmmt03m1mmm013m2mmmmtmtt3mmt3m2mmt3m0mm2mmt3mm3m2mmtttmtmmttmmt2m1mm2mmtt2m1mmt2m1mm2m1mmt2m1mm2mmttt2tmm1tmmmt2m1mm2m1mmt2m1mm2m1m0mmt2m1mtm0mmt2m1m0mm2m0mmrtttttmmmtmt2tmmmmtt2mmt2mm2mmt20mm1mm02mmmttt2tmm1mm2mmt2m1mm2mmt2m1mm2mmttttmtmtmmttm2m1m0mmt2mtmmmtt20mm1mm20mm1mmt20mm1mm2mmttt20mm1mm2m1mmt2m1mm2mmt2m1mm2m1mmttttmttmmmttmmtmmttm1mmtmmtttmmmtmmtttttttt0q4;q4;0mmmmmmtm0tm0mmmtt0tmmm0tmtmmmt0tmmmt0tmmmmttt0mm0mm0mmtmmttt0mm0mmtmmttmmmrttttttm0tm0tmtm0mmmmtt00tt0ttmmmmmmtmtmmmrtmmmmtm0mmtrtt1mm0t1mmmmttm1mm1mmttm1ttm0mmmmtt1mm1mm1mmt0ttmtmmmtmt0mmm0tm0ttmmmtmtmmmt0tmmt0tmmmm0tmmmtttt00mm0mm0m0mm0t0mm0m0mm0tmmtmmt0t0m0mm0mm0tmmttmmm0tmmt0mm0mmt0ttmmmt0mm0ttmmmmt0m0mm0mmttt0mt0mm0mm0mt0mm0mmt0mttmmm0mmttmmmtttmmmmtttttttttm0mt0mtmmm0t0mmmmmm0tmt0mm00mmmmttmtm0tm00t0tm00rt0mmmmmtmrt0mmmmmtm0t0tm0rt0mmmmmrt0mmmmmmrt0mmmmmtm0t0rt0mmmmmmrt0mmmmmtm0rt0mmmmmmmrt0mmmmmtm0t0tm0t0tm0rt0mmmmmmmrt0mmmmmtmtm00rt0mmmmmrt0mmmmm0rt0mmmmmmmrt0mmmmmtm0t0tmtm00r0mmmmr0mmmm0r0mmmmmmr0mmmmtmtm0r0mmmm0tm0r0mmmmr0mmmmmmm0t0rtt0mmmmtm0mmmt0tt0m0ttmmmm0mmmm0ttmmmmtt0mmm0mmt0t0mtm0mtmmmttm0tm0mmmt0mmmmtt0t0ttmm0mmm0mmtmtmm0tmmtmt0mmmt0ttmmmtm0mm0tmmttt0mmmmmtt0mttmmmt0mmmtmmttmmmttrtuttmtmmttmmmttmtmtmmtttm0mmt1mmmtmmttttmmmtmt0mmttt0m0mmmmmttttmmm0mtmmt0mm0mmttt0m0mm0tmm0mmt0m0mm0mmtt0mm0mm0mmtttttmt0mmmmtm0tmtmm0mtm0mmttttrt0mm0mmmm0mmmt0mm0m0tmmtmmtt0m0mrtt0mmmmmmm0mtm0mmttt0mt0mmt0mmm0mmt0mmmttmm0mmtttmtttmmmtmmtttmmtmmtmmtttmmmmtttmmmmm"
theorem cC160 : scC16.run [] [qC160, qC161, qC162, qC163, qC164] tC160 nC160 = true := by decide +kernel

noncomputable def tC161 : Tr := srch% scC16 (root true 36) "tp0;m"
theorem cC161 : scC16.run [nC160] [] tC161 (root true 36) = true := by decide +kernel

noncomputable def tC162 : Tr := srch% scC16 nC162 "rsrtttmtm2t2mmt2m1m0mmmtm01mmtm2mmttt2m1ttmmm0tt2tmmmmm2t2mmm1mm2m1mt0m1m0mmm2t2m1mm0tmmm12t1mmmmt0mm02mmmt2tt2mmmm1ttmmm0tmmtmmt2m1m0mtmm22mm1m0mmtt1t2t2mmmtmm2mmt0tmmm0mtm2mm2tmmt1m0mm1m0mmt2tmmt1m0mtmm1m0mm1t2mmm0mtmmrttttmtm3m2mmtt3t3mmm2tmm0tmmmtt3m2m0mm1mm0mmtmmtt3m1mm13mmmt3tmm2m01mmm13mm0mmttttt13mm0mm3m2mm3m2m1mm3m2m0mm3tmmt2m0mm2m0mmt3m2m0tmmm3m2m0tmmmttttmtm3mmtt3t3tmm2m1mmm2t32mmmm1tmm0tmmtm3mm2m1mt0m3mt2mmt0mmm0mmt3m2mm3m2mmtt3m2mm3m2mtmmt3m2m0mm3m2m0mmttttt3m2m1mm3m2mm3m2mm3m2m1mmt13mm0mm3m2m1mmt3m2m1m0mm3m2m1mmtttttttttt2m01q0;mq1;2m01mm0mm02m1mmm0mm0mmmmmtmt2mm02mmmtt0mmt2mm2mmt2m0mm2m0mmttt2m0mm1mmt2m1mm0mmt02mmm02mmmttttmt0t1mm10mm0mtm10tmmmmmtt01mt0mtt1mmmmm1m0tmmm0m1mm0m1mmt0t1mmmm0t0mm10mmmtmmtt010tmmtm1mmt0mmt0mmm1tmtmm0mm01t0mm0m1tmmmtmm1m0tmmtmmt0t10m10mtm1mmm0mm1mmt1t0mmm0m1mmm010m1mm0mm1m0mmtt0t1t0mmmtmm10mmmt1m0mm1mm01tmmtmmtmmt01tmm0mmtmm01mm1mmttstttttt012q2;mmq3;1m0m1mm1m0mm1m0mm1mm0mmt01mmm0120mmmmmttm1mtmmt1tmm0mm1m0tm2mmmttmt0t1m0mmmmmtt0mm0mm0t1mmmtmmt0t1t01mmm0m0mtm1mmtm0mmt1ttttt0mmmmmmmttt0mmmmm1mmtt1m0mm01tm1mmmms0ttmm1mmtt2m1mm2m1m0mmt2m1m0mt2mm2m1m0mtmtmm1mmt0t0m2mmmt2tm2m1mm1mm2t2t2mmm1m0mtm2m1mmt2m0m1m0m2m1mtm0mmm121mtmt0m21m0mmmmtmm0tmtmmt2mm2t2mm2t2t1mm2m1mm1m0tm2mmm2m1m0mt2tm1mm1m0tm0mmm2ttt1m0mmmmm1ttmmm0ttt0m2m1mmmmmt2m1tm21mmmm2tt2m1mmmmt1t21m0mmmm0t2m10mmmmm1m0m2m1t2m1mmmm01t21mmm21m0m2t1m0mm1m0ttmmmt21mtm021mmmm1mm21m0tt21m0mmmmmt21tmmm1m0tmmm21m0t2m1mmmm1m0mt2m1mm21mm1m0mm1m0mttmmmm1m0mmtm20mt20mmm20ttmmmt2m1mm20tt2m10mmmmmtm2m10t2m1mmmmm10ttmmmt210tmmmmm210mt2m1mm210mmm1m0mm0t2m1mmmm1m0mtm210mmm1mm0ttmmmtm2m10tmmmm0m1tmtm21m0mmmtm20mtm2mmmmtm2tm2tm2mtm12m1tm21mm1mmmm1m0tm2mmm1mm01tmtm21m0mm1mmmm00tmmmt2m1m0mstt0m0tmmtm3mm0mtmmmmmtt1mmmmmt010mm0mmt1m0mst0mt0m2m1m0mmm0mmt0mt0mstt0m0mtm3m0mm0mtmmmmmm0mmmt0mtt1m0ms0mm0mmmmm1mm010mmtmm1m0mmtt0t10m1tmmm0mm1mmt1m0mm1mm01tmmtmmt1m0mmtt1mmmmt0t1mm1mm1mtmm01mtmm1m0mmttttmmtmmttmmtmmttmmmrttttmt0mm0tm1t0mm0mmmtm01tm0tmmtmtmmmtm01tmtm0mmmtm0mmtttrttttt2m1m0mq4;2m1m0m2m1mm2m1mm2m0mmmmmmt0m0mm0mm1mt0mmm1m0mmrtttm1mmt1m0mm1m0mtm1mmttt1m0m1m0mtmt1mmm2m1mm1mm1tmmmrttmttm2tm32m1mm1mm0mmt2t3tmmmm0tmmtm2mm2mt0mtt2mmmmmtt2mm2mm2tmmtm0mmttmmt2mm2tmmtmttmmmtttm1mmttt1mmmm2mmt1tmmm1tmm0mmttt0mm10mm0m0mm1mmt01mmm01mmmttt01tmmmtm0mm010mmmtmm0t1mmmtmmt01mmm01mmmrrttttmtm0mmtrtmmmttt1mmmmmt1mm2mmtt13mmm1tmmmt123tmmmmm1t3mmmmtttt1mm1mm13m2mmmt13mm0mm013mmmmt1t3mmm0mmt13mm0mm12mmmtttmmtt3m1mmt3m1mm3m1mmt1mm1mmttt13mmm013mmmm1t3mm3mmtm0mmt3m1tmm0mm13m2mmtmmttttmtmmtmt0mmtmmtt2mm0t2mm2mmmt02mmmt2mm0mmttt2mm02mmm02mtmmmt02mmm01mmmrtttmmtt3m0mmt3m0mm3m0mmt03mmm03mmmttt03mmm13mmm0t3m2mm3m2mmtmmt3m0t2mmmm03m2mmmtttttttttmtm3m2m1m0m3mm3m2mm3m2mmmmmtm3mtmmttt3mm3m2mmt3m2mm3m2mm3mt2mm2mmttt3m2m1mm3m2m1mm3m2m1m0mmt1t3mm2mmm3m2m1m0mmttttmttm0mmt2m1mmtmmtmmtt2m1mmt1mm2m1mmt1mmt2mmmtt2mtm1mm2mtmmtt2mm2mm2m1mmtttmtmt1tmmm1m0mmtttm1tmtmmm1mmt1m0mm1mmttt1mm1mm1mmt1mm1mmtttttmmmtmtmmtt0tm0mmtmm0tm0tm0mmmmtm0tmmmttt0tmmm0mm0mmtmmrttttmmtt0mm0mtmm0tmmmttt0mm0mm0tmm0ttmtmtmmmtmm0tmmtt0mm0mtm00m0mtmm0tmmmt0m0tt0mummmmm0t0ttmttm0t0t0mm0mummmm0mtm0ummmmm0tummmmmttt0mmmmmmmt0mttm0mtmummmummmtt0m00t0mtttummmummmtummmummmttummmummmtummmummmttt0mummm0mmt0mmmmmmt0m0mmmmmttt0mm0mmt0mmmttmmmtttttmmtm0mmttm0mtm0mm0tmtmmtmmttt0m0mm0m0mm0mt0tmmm0mmt0mm0mtmmttt0mtmmmtmmttmmtmmttttmtmmttmtmttttmttmr0mmmr0mtmmmmmmttmmmmttmmmttmmtmmttmmm"
theorem cC162 : scC16.run [] [qC165, qC166, qC167, qC168, qC169] tC162 nC162 = true := by decide +kernel

noncomputable def tC163 : Tr := srch% scC16 (root false 36) "ttp0;tttmmtmmmm"
theorem cC163 : scC16.run [nC162] [] tC163 (root false 36) = true := by decide +kernel

end AK
