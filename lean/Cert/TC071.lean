import Cert.TC070

/-! # The search tree of box C07, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC070 : Tr := tieT% scC07 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmABAmmmmmmmCACBABCBAAmAmCmmmAAmCmmACmmmCAmmmBCAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC070a : Tr × Tr := (tieT% scC07 3 1 "m", tieT% scC07 3 2 "BmBmm")
noncomputable def fC070b : Tr × Tr := (tieT% scC07 3 3 "m", tieT% scC07 3 4 "m")
noncomputable def fC070c : Tr × Tr := (tieT% scC07 3 5 "m", tieT% scC07 3 6 "m")
theorem rC070 : qC070.run scC07 [] aC070 [fC070a, fC070b, fC070c] = true := by decide +kernel

noncomputable def aC071 : Tr := tieT% scC07 3 0 "AmBmBCmCABCABCBAAmAmmmAmAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC071a : Tr × Tr := (tieT% scC07 3 1 "m", tieT% scC07 3 2 "BmBmm")
noncomputable def fC071b : Tr × Tr := (tieT% scC07 3 3 "m", tieT% scC07 3 4 "m")
noncomputable def fC071c : Tr × Tr := (tieT% scC07 3 5 "m", tieT% scC07 3 6 "m")
theorem rC071 : qC071.run scC07 [] aC071 [fC071a, fC071b, fC071c] = true := by decide +kernel

noncomputable def aC072 : Tr := tieT% scC07 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmABAmmmmmmmCABCABCBAAmAmCmmmAAmmACmmmCAmmmBCAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC072a : Tr × Tr := (tieT% scC07 3 1 "m", tieT% scC07 3 2 "BmBmm")
noncomputable def fC072b : Tr × Tr := (tieT% scC07 3 3 "m", tieT% scC07 3 4 "m")
noncomputable def fC072c : Tr × Tr := (tieT% scC07 3 5 "m", tieT% scC07 3 6 "m")
theorem rC072 : qC072.run scC07 [] aC072 [fC072a, fC072b, fC072c] = true := by decide +kernel

noncomputable def aC073 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC073a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC073 : qC073.run scC07 [] aC073 [fC073a] = true := by decide +kernel

noncomputable def aC074 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC074a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC074 : qC074.run scC07 [] aC074 [fC074a] = true := by decide +kernel

noncomputable def aC075 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC075a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC075 : qC075.run scC07 [] aC075 [fC075a] = true := by decide +kernel

noncomputable def aC076 : Tr := tieT% scC07 1 0 "AmAAsAAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC076a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC076 : qC076.run scC07 [qC073, qC074, qC075] aC076 [fC076a] = true := by decide +kernel

noncomputable def aC077 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC077a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC077 : qC077.run scC07 [] aC077 [fC077a] = true := by decide +kernel

noncomputable def aC078 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC078a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC078 : qC078.run scC07 [] aC078 [fC078a] = true := by decide +kernel

noncomputable def aC079 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC079a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC079 : qC079.run scC07 [] aC079 [fC079a] = true := by decide +kernel

noncomputable def aC0710 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0710a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0710 : qC0710.run scC07 [] aC0710 [fC0710a] = true := by decide +kernel

noncomputable def aC0711 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0711a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0711 : qC0711.run scC07 [] aC0711 [fC0711a] = true := by decide +kernel

noncomputable def aC0712 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0712a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0712 : qC0712.run scC07 [] aC0712 [fC0712a] = true := by decide +kernel

noncomputable def aC0713 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0713a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0713 : qC0713.run scC07 [] aC0713 [fC0713a] = true := by decide +kernel

noncomputable def aC0714 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0714a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0714 : qC0714.run scC07 [] aC0714 [fC0714a] = true := by decide +kernel

noncomputable def aC0715 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0715a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0715 : qC0715.run scC07 [] aC0715 [fC0715a] = true := by decide +kernel

noncomputable def aC0716 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0716a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0716 : qC0716.run scC07 [] aC0716 [fC0716a] = true := by decide +kernel

noncomputable def aC0717 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0717a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0717 : qC0717.run scC07 [] aC0717 [fC0717a] = true := by decide +kernel

noncomputable def aC0718 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0718a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0718 : qC0718.run scC07 [] aC0718 [fC0718a] = true := by decide +kernel

noncomputable def aC0719 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0719a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0719 : qC0719.run scC07 [] aC0719 [fC0719a] = true := by decide +kernel

noncomputable def aC0720 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0720a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0720 : qC0720.run scC07 [] aC0720 [fC0720a] = true := by decide +kernel

noncomputable def aC0721 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0721a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0721 : qC0721.run scC07 [] aC0721 [fC0721a] = true := by decide +kernel

noncomputable def aC0722 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0722a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0722 : qC0722.run scC07 [] aC0722 [fC0722a] = true := by decide +kernel

noncomputable def aC0723 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0723a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0723 : qC0723.run scC07 [] aC0723 [fC0723a] = true := by decide +kernel

noncomputable def aC0724 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0724a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0724 : qC0724.run scC07 [] aC0724 [fC0724a] = true := by decide +kernel

noncomputable def aC0725 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0725a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0725 : qC0725.run scC07 [] aC0725 [fC0725a] = true := by decide +kernel

noncomputable def aC0726 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0726a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0726 : qC0726.run scC07 [] aC0726 [fC0726a] = true := by decide +kernel

noncomputable def aC0727 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0727a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0727 : qC0727.run scC07 [] aC0727 [fC0727a] = true := by decide +kernel

noncomputable def aC0728 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0728a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0728 : qC0728.run scC07 [] aC0728 [fC0728a] = true := by decide +kernel

noncomputable def aC0729 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0729a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0729 : qC0729.run scC07 [] aC0729 [fC0729a] = true := by decide +kernel

noncomputable def aC0730 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0730a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0730 : qC0730.run scC07 [] aC0730 [fC0730a] = true := by decide +kernel

noncomputable def aC0731 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0731a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0731 : qC0731.run scC07 [] aC0731 [fC0731a] = true := by decide +kernel

noncomputable def aC0732 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0732a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0732 : qC0732.run scC07 [] aC0732 [fC0732a] = true := by decide +kernel

noncomputable def aC0733 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0733a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0733 : qC0733.run scC07 [] aC0733 [fC0733a] = true := by decide +kernel

noncomputable def aC0734 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0734a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0734 : qC0734.run scC07 [] aC0734 [fC0734a] = true := by decide +kernel

noncomputable def aC0735 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0735a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0735 : qC0735.run scC07 [] aC0735 [fC0735a] = true := by decide +kernel

noncomputable def aC0736 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0736a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0736 : qC0736.run scC07 [] aC0736 [fC0736a] = true := by decide +kernel

noncomputable def aC0737 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0737a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0737 : qC0737.run scC07 [] aC0737 [fC0737a] = true := by decide +kernel

noncomputable def aC0738 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0738a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0738 : qC0738.run scC07 [] aC0738 [fC0738a] = true := by decide +kernel

noncomputable def aC0739 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0739a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0739 : qC0739.run scC07 [] aC0739 [fC0739a] = true := by decide +kernel

noncomputable def aC0740 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0740a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0740 : qC0740.run scC07 [] aC0740 [fC0740a] = true := by decide +kernel

noncomputable def aC0741 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0741a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0741 : qC0741.run scC07 [] aC0741 [fC0741a] = true := by decide +kernel

noncomputable def aC0742 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0742a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0742 : qC0742.run scC07 [] aC0742 [fC0742a] = true := by decide +kernel

noncomputable def aC0743 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0743a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0743 : qC0743.run scC07 [] aC0743 [fC0743a] = true := by decide +kernel

noncomputable def aC0744 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0744a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0744 : qC0744.run scC07 [] aC0744 [fC0744a] = true := by decide +kernel

noncomputable def aC0745 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0745a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0745 : qC0745.run scC07 [] aC0745 [fC0745a] = true := by decide +kernel

noncomputable def aC0746 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0746a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0746 : qC0746.run scC07 [] aC0746 [fC0746a] = true := by decide +kernel

noncomputable def aC0747 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0747a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0747 : qC0747.run scC07 [] aC0747 [fC0747a] = true := by decide +kernel

noncomputable def aC0748 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0748a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0748 : qC0748.run scC07 [] aC0748 [fC0748a] = true := by decide +kernel

noncomputable def aC0749 : Tr := tieT% scC07 1 0 "Amm"
noncomputable def fC0749a : Tr × Tr := (tieT% scC07 1 1 "m", tieT% scC07 1 2 "m")
theorem rC0749 : qC0749.run scC07 [] aC0749 [fC0749a] = true := by decide +kernel

noncomputable def aC0750 : Tr := tieT% scC07 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmABAmmmmmmmCABCABCBAAmAmCmmmAAmmACmmmCAmmmBCAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC0750a : Tr × Tr := (tieT% scC07 3 1 "m", tieT% scC07 3 2 "BmBmm")
noncomputable def fC0750b : Tr × Tr := (tieT% scC07 3 3 "m", tieT% scC07 3 4 "m")
noncomputable def fC0750c : Tr × Tr := (tieT% scC07 3 5 "m", tieT% scC07 3 6 "m")
theorem rC0750 : qC0750.run scC07 [] aC0750 [fC0750a, fC0750b, fC0750c] = true := by decide +kernel

noncomputable def tC070 : Tr := srch% scC07 nC070 "strttttmt02tmtm2mmmm2t2t2mmt1mmm1m0tm2mmmtt2m1m0mm2m1mmt1mmm1tmtmm0t02mmmt0mmmmttt2tmm12mm0m2mm1m0m2mmt2m1m0mm2m1mm2tm2mmt1mm1mmttt22mm1tmm00mmm22tmtm2mm1tm21mmm0mm12tmmm001mm2mm2mmt21t22m1mm21mmmm0tmmt2mm2mm121tmm0tmmm0tmmm00tmm2mm2m1mm2t2m1m0mm2m1mm1t21m0mm1m0mm2mm0t2m1mm0mm02tm2mm11mmmmt2tt2m1mm22mm1mm2t2m1mm2m1mm1m0mm1t21mmm21mmm0tt2mm2mm02mmmt2t2mmm1m0tmmmtt2m1m0mmm2mm2t2tmm1tttmmmm0tmmtm2mmt2m0m2mmm1t21m0mm1mmt1m0mmm0t0ttmmm2mmt0m2mmmt2m1mm2mmttt2t2mm1mm1t2mm1mm0t2mm0mmt1mm0mm12t2m1m0mmt1mmm2t1mmtmm1mtmm020mmt0mmmt2m1mm1mmt22mm11mm0m0t2mmmtmm22m1mm1t1mm1mm0tmmt2m1mmmt12t2mm2m1mmt1mm1mm0t0mm2mmt2mm2m1mm2t2mm2mm1tm1mm0tm0mmttmm2mmtttmtt2mm2m0mm2ttm2mmt2m1mm2mm1t21mmmt21mm0mmmt0mm0t2mmm2tm2m1mmtm1mmttt02m1m2mm2tmm1tmmt0tmmmt0m0mmm2tmm1m0mmt02t0mm2m1mm1mmm1t20mm2mmm0tmmmt02tmm1mm2tmm1mm2t2mm2mm1tm2mm0tmmtmmttt2tm2mm12tm0mmtmm0tm2mm2m1mm02t2m1mmt2mmm12tmmtmmt2mmt0mmm2m1mmt2m01mm1tmmtmm2m11mmt0m0mm0mmt12tm2mmt1mmm0tmmtm2mm12tmmtmm0mtmmtttttttz01mzz0mt1mzmt0m1tmmm0mm0t1mmtm101mmmmtmtmmt01tt01mmm01010tmmmmmm1tm0m1t0mm010m1tt0mmmt0mmmmmtt1mmm1mmmm0tt10m10tmmmm0mmmmt01tm101tmtmmmmmm110mttt1mmmmmmmt10t10mmmm1m0mm0mm1mmtm0tmmmt01tmt0mm11tmmm0m1mmmtm1mm11tt1mmmm0mm0tmmt1mmm010t1mm01mmmtmtmm0ttmm0t1mmmmt1mmt1mmmt1m0mm01mmmtt01t0t10mmmm1tmt0mmmtm0mm01tm0mmtmm1tmmtmm0ttmmmt1mmttmmm1ttm1mmtt1mmm1mmt0tm0mmm0ttmmmt1mmm010t10m1mm0mm1mmt10tmmtm1mm0tmmm10t1mmttmmmt10m1mtmm0mm1m0mtmm0mtm1mm0t10mmm1tmmmt1tmmm01tmmmmt11m0mm0m1mm1t1mm1mm0mm0t10t1mm1mmt1mm10mmm0t1mmmt1mtmm1mmt101mm101mmtm1mm0mm0m1mm100mm1mm0mmtt1m0mm11mm0mmt01t1mm1mmmtmm1m0mmtt0t10t1mmmt1mm1mm0tmm1tmmm10tmmt1mmm0mtmmt1tmm0tmmtmmt1m0mm1mm0t10mtmm0mm10mm0mmt1m0mm1mmt01t0mm0mm0tmmtmm1mt0mmm010mtmmt0mmmt1mm1mmtt0t10mm0mm10mm0mmt1tmm0tmmtmm1m0mtmm0ttttt1mmmmmmmt1mt0mmm0mmt0mt1mmttt1mmmmmmtutttmtmtm2tm2m0mmtm0mmttt0ttt1mmmmmtm2mmm2mmt2tmm0tmmm2mmttt2m0mmt2m0mm2m0mmt12mm0mmt1mmmttm2mmt1mmmtttttttq0;mmmmtmt2mm2m1mmttt2m1tmm0mtmt2mmttt2mmmmmmmtmmttttmmt2mm2mmt2m1mmt1mmmttm2mmtmmtttttmtm0mmt0t0mm10tmmm0ttmmmtm0mmt1mm1t0mtm1mmm0tm10mtm1m0mm0mmmt0t10mm0mm1mmt1m01m0tmt1mtmmm0mtm1mm1t1t1m0mmm0tm0mmm1m0t1m0mmmt10mmm1m00mmm0tm10tm1mmmmmt011mmt1mt0mmmmt1mmm1mm01m0mm1mmt0t10mtmmm10t1tmmmmtm10tmmmm0mmt01tmmtmmtmm1tmm0mtmm0tt10mmtmm10mm0mm10tmmm0tmmmt1m0tmmm1mmtt0t10m1tm0mmm0m1mm1t0m10mm0mm0101mmmmm0mtmmt1tm1m0mm0mtm1mm1t1mm1mm0t10mm0mm01mtmm1mm1mm0t101t0m1tmmmm0mm1tm01t0mmmmmm0mtmm10m01mm1t1mmmm0mmttt10mm01m0mm1mm0mm1mm1tmm01mmmt01t0mt1mmm0mmtt0mmm0mm1t1m0mm0tmmm0tmmtmm010tmmtmm0tmmtmm1tmm0mmtt0t10tmmtmm0tmmtmm10mtmm0mtmmt1tmm0mm01tmtmmtm0mmm0t10mm0mm10mm0mmt01t0mmtmmtmmtmm0mmt01t0mm0mmt0mm0mmt1mm01mmm01t0mmmtmm1mtmmtt0t10mm0mm10mm0mmtt1m0mm1mm0mm0ttttmmmmmt1m0mm1m0mmt0mt0mmttmmmmttttsttttzmmmt1mm01mm10mmmtmt01mmmt0m1mm01mmmttmt0mtmmmtmmtstt01mm1tmmm01mm10mmm0t1mm1mmt10mmmt10m10mmmmmttt0m1m0mm01mmm01t0mmmmtm101mtmmm0m1mtmmt0m1mt01mmmm01mmt1mmmt0mmmt00mmm0mmtt0t0ttm0mmmm0mmtmm0t00mmmt0mmmtm0mmt00mmt0mmm0mmttt0mm0mm0mmt0mmtmmm"
theorem cC070 : scC07.run [] [qC070] tC070 nC070 = true := by decide +kernel

noncomputable def tC071 : Tr := srch% scC07 nC071 "rtutttttttzmmtmmtmmtuttmtm2tm2m1mm0mmtt2tt2m11m0mm0m2mm22m1m0mtm2mm12m1mm00m2mm02tm2m1mm1mtm0mmmummm1t21mmm21m0mtmt21m0mmmm1m0mm0t20mtm2mm0mm2t0m02ttm2mmtt2mmmmtmttmmm2mmt0m20m2mm0mmm10mtmtmm0mt2mmt0mmmtm2tm2mmmutmmmmtt2mmmmmttm11tmtmt11mmmt111tmtm11mmm0mtm1mm0mtm1mm0m1mmmtm0m1tmm0mm0tm100m1m1mmtm10mm0mm0mmtmtm1tmtmmm1tmmtmmtt1m0mm1mmt1mmmtttt11mmm1m0mtmm0t1mmmmt1m0tmmtmmt1m0mm1m0m1mmttttt1m0mmmmm1mmt1tmm0mtm1mmt1m0mm1mmtttt1mm1mm1mt0mmmt1mm1mmtt1mmmtmmttttmtmtmmtttm1tmtm1m0mmmt1t1t1m0mtmmm0tmt10mmmmt1tmmmm1m0mm0t10mmm10mtmmmtm1mm1m0mmttt0mmmmmtttt1mm1m0mmt01mmm010mmtm1mmmt0t1tmmt0mmmmt1tmmm0mmt1mmmtttmmmtmmttttmmtmmtmmttmmmttttmtt0mt0mtm0mtm0tm0mtm0mtmmt0mtmt0m0tm0mummmummm00mtm0ummmummmummmuzmmmm0tmtm0mmmutttmm1m0mmt1tt1mm1t0mmm0mtm0mmtutttt2m1m0mt2mmmmmmtmmmmtmm0tmm1tmt1tmttmmmmm1tmmtmt0m1m0mmm11ttmmtmmm0m1mmtttmmmt1t1mmt1m0mmmtmtmm1tmmmtt0tumtmmt0tmmt0t0mtm0tm0m0mmm0mt0t0mt0t0mummmmummmmmummmm00tmttm0t0tm0ummmmm0ummmtm0ummmummmmt0t0mt0ummmummmmm0tummmmmmmm0m0mmmmt0mtm0tm0m0mmm0tm000mmmmt0mt0t0tmmmmmmmt0t0mtmm0m0mm00t0ttt00mt0mt0mmmmmmmmmmmmut1tmmmmtmmmt0m0mm0t0tmmmmtm0mmttt00mm0mt0mm0tmmm0t0mm0mtm0mtm0m00mmmt00mm0t0mmmmu1m0mtmmt1mmm0tmmmu1tmtmmt1m0mm0m1m1mtmmt1t1tmm0mm01m0mmt1mm0mmt1mmt1mm100mmmm1t0mt1mmmtmmt10mt1mmm0mt1mm1mmtttmmmmtt0t0mmmtmm0mm0mmtt0tttt0mmmmmmtttt0m0m0mmmmmm0mm0t0mmmtmmttt0tmmtmm0tmmtmmt0mm0mmtt0mmm0mmttt0mmttmmmmmttrtttmtmt0mmmtttm0mm0t10mm0m1tmmmmt01t0mm01ttm1mmmmtmmtmmm0t10mmmm0mmtt0mt0mmm0mm01mmmtt0tt10mm0mm1mm11tmmt0mm0mtm0mmtmmttm0mmt01mmm01mmm0t11mt0m1m0mmmt0m1t1mmmtmm0m1mt0mm0mm1mmt1ttm0mmtm0mmt00mmm0tmm0tmmmt01mm1mm1mmt01tmmtmmtmm01mmtmmtttmtmtmmtt1mm1tmm0mtm1mmt1mt0mmm1mmtt1tmtm1mmt0mm0mm0t11mmmmtmmt1tmmt0mmm1m0mmttttttttm0m0tm0mtm0mtm0tm0mt0mtm0mrmmm0tm0rmmmrmmmrmmmrmq0;mttm0mt0m0tm0mtm0tm0mrmmmrmmmt0mt0mtm0mrmmm0tm0rmmmrmmmrmmmrmq1;mrmq2;m0rmq3;mt0trmq4;m0t0t0rmq5;mt0rmq6;mrmq5;mm0t0rmq5;mmmmmmmt0t0t0t0rmq7;mmmmmmmmmm0t0mtm0mt0mt0mtm0mtm0mt0mrmmmrmmm0tm0tm0mtm0mrmmmt0mt0mrmmm0rmmmrmmmrmmmrmq8;mrmq9;mrmq10;0tmmmt0trmq11;m0t0rmq12;mt0t0trmq13;m0t0rmq14;mrmq13;m0rmq15;mmmmmmmmmm0mm0t0tt0rmq16;mt0t0trmq17;m0trmq18;m0t0rmq19;mrmq19;m0rmq19;mmmmmmmm0t0t0rmq20;m0t0t0rmq21;mmmmmm00t0t0rmq22;mmmmmmmmmmmm0mmmmmtmtm0mmtt0mtmm0mtmmtt0tmmmmmttt0mm00mmmt0tmmmmt0mmmttt0mm0mtmmt0mm0mmt0mmtmmtttmmmmtrtutttmtmmtttmm1tmt0ttmmmtmm1mmtm0t1mmmttm1mm1t1mmmmtt1m0mt1mmm1mmtmmttttmmtmmtmtmmttmmtmmtttmtttmmtmmmttmmttmmmttttm1mmt1mtmmmtmmtmmtttmtmmttm0tmmtm0mtmmt0tm0mt0mtm0mtmm0mt0mmmt0tmmm0t00tmmmm00tmmmtmm0tmtm0mmm0mmttt0mm0mmtmmttmm0mmttt0mtmm0mmtmmtmmtttttttm0tm0tm0tm0mtm0mtmtm0m0mtmrmmmt0mtm0mtm0tm0mtmrmmmt0mtmrmmmrmmmrmq23;mrmq24;mtt0mt0mtm0mtm0mtm0tm0mrmmmt0mrmmmrmmm0tm0mtm0mt0mt0mrmmmrmmmrmmmrmq25;mrmq26;m0tt0rmq27;mt00trmq28;m0t0trmq29;mrmq30;mtrmq29;mmmmtt00trmq29;mrmq28;mtrmq28;mmmmmmm0t0trmq31;m0t0rmq32;m0trmq33;mmm00trmq34;mmmmmmmmmm0tt0t0rmq35;mt0rmq36;mt0trmq37;m0t0trmq38;mmmmmmmm0t0t0t0trmq39;m0trmq40;mmmmmmmmmmmmmttmmmttmmmtttm0m0mm0tm0m0tmmmm0t0t0tmmtmmmmmmtt00tmtmmmmtm0m0mmttt0m0mm0mm00mmm0ttmmmtmmttt0mm0mmt0mt0mmm0mmtt0mmm0mmttt0mmmtmmtmmttrtttmmutmmtmtmmttmt00mmmm0tmmmttt0mmmtmmt0mm0mmttttmsmtq41;mtt0m0mtmttmmmmmtmt0mtmmmtmttmm0mmtt0mttmmmmt0mmmtttmtmrmrmtq42;mttmtmmmmttmmttttmmmmmtttmmmtmmtttmmttmmmtmmttmmmm"
theorem cC071 : scC07.run [] [qC077, qC078, qC079, qC0710, qC0711, qC0712, qC0713, qC0714, qC0715, qC0716, qC0717, qC0718, qC0719, qC0720, qC0721, qC0722, qC0723, qC0724, qC0725, qC0726, qC0727, qC0728, qC0729, qC0730, qC0731, qC0732, qC0733, qC0734, qC0735, qC0736, qC0737, qC0738, qC0739, qC0740, qC0741, qC0742, qC0743, qC0744, qC0745, qC0746, qC0747, qC0748, qC0749] tC071 nC071 = true := by decide +kernel

noncomputable def tC072 : Tr := srch% scC07 (root true 36) "trp0;strtttmtt1mm1mm12ttm1mmt1mm1mmtmt2m1mmm0tmt0m2mmmtm12tm1mmmmttt2m01mm0ttttttt2m1mmmmmmmmmtmt2mmm12tmmm0mmt2t2mm1mm11mm0mm1t22mm1mmm0tmmmt2tmm1tmm0m0ttmmmm12t1mm1mm0tmmm0tmmtmmttt12tm1mmt1mm1mm0tm1mm1mm2t1mmt1mmm12tmmtmtmm0t2mmt0mmm1tmmmt12mm0m0t1mmmm012mmmt2m1mmmt012tm1mmtmmtmmtm1mm12tmmm0mtmmtttttttttt2m01mmq0;2m01mm2m1m0mm2m01mm2mm2m1m0mm2mmmmmt1mm12mtmm0mttmm1mmttt1m0m1m0mtmt1mmm1mm12mm0mmt12mm0mm12mm0mmttt12mm0mm12tmm0mm0tmmtm1mmt2m1m0m2m1mm12mmt0m1mmmt12tmmtmm0mtmm12mm0mmttttmt0t1mm10tmmtm1mtmm0tt1mmmmtmtmmt0mm1t1mtm0m01mmmm0t0mmtt0m1mmmmm0mt0mmmt0t10mtm1mmm10mt1mmm0tmmmt1tmmtm0mm01tmmmtmm0t1mm10tmmm0mmt0mm0mmtt0t10mt1mmtmm0mm01t1mm10mt0mm10mm0mmmtmm1tm1mmmt01tmt0mmmmtmm0mm01t01t0m10mmm0mm0mtmm01t1mm1m0mmtm0mm1mm0mt10m0mm0mm1mm0t1tmmmmt1mm0mm1tmmtmm0t10tmmtmm0mm1t0mmm0tmmtmmt0mmt0mm0mmtt0t10mm0mm10mtmm0mmt01mmmt01mmm0mm0t10mm0mm10mmmt0mm0mmt01tmmt0mmmt0mmm010mm0mmtmmttt010mm0mmt0mm0mm010mmm1m0mm0ttttmmmmmt0mm0mmt0mt1mmttmmmmtttstttt1ttm2mmm0mtq1;2mm1mm1mm1mmt1m0mm1tm0mm0m0mmttmtm11m0mm0mmt1tt2mmmm0tttmmmmt2mmtmm1m0t2mm0mmtm2mmttmtt01mt01m0m1mmmmmmmtt0tmmm01mmmt0mm0mmtt01t0mmt0m1mmmtmt0mmmt1m0mm11mtm0mm0tm0mmm010tmmmtmmst0tmmt02mmtm02mmm02mmt02mmm0mtmtmm00mmtt0mmm0mmt0ttmm0mmt12t2m1mm2m1m0mt1mmmtm1mm0mt2mm2tm2tmm1mm1m0mtm2mm0ttmmmst0mttm0m0tmmmtt0mt2mmmmmmmm0t2mm2m1mmttt2m1mmm2mm2m1mmmt0t10mmm10mm0mmtttts00m2mm02mmm0t2mm2m0mmt2m1mm2m1mmm1mm1mm1mm1mm010mtmm0mmt1m0mm01mmmtt0t10mm0mm10mm0mmt1mtmm1m0mm0t10mmm1mmt1m0mm1m0tmmtm1mmt01tmmtmmt1m0m0mm1m0mm01tmmtmmt1m0mm1m0mmttt01mmt1mm1mm01mm1mm0ttmmmt0mm1mmt0mt1mmtmmmttttttttt0q2;q2;0mmmmmmtttmmmtmmtt0mm0tmtmmmtmmtttmmmtmmmp1;m"
theorem cC072 : scC07.run [nC070, nC071] [qC071, qC072, qC076] tC072 (root true 36) = true := by decide +kernel

noncomputable def tC073 : Tr := srch% scC07 (root false 36) "trtttttmmtmtm0mmtt0tmmm0tmmmt0tmmm0tm0mmtmmttt0tmt0mmmtmm0mt0mm0mmt0tmmm0tmmmtt0m0mm0mm0mtmmtt0tmmtmmt0mmmtt0mmmmrtttttmttm0mmt010tmmtmtmmm0tm10mmmtm0mmuttq0;mmmt0mmmtttt0mt0mmm0mm0mm01mmmt1m0mm0mmutttmmtt1mm1m0mmt1m0mtm1mmtt1m0m1m0mmmmtmmtttmtm1mmuttmtm2tmmmtt2m0mmmmmtt12tm12tmtmmmmm0mmmmttmmt1mmmtut1mm1mmtttm121mmmm12t120mmm0mtmtm01mmm1m0mt0tt1mmmmtm0mmtt0m2mmmmt1mmmtm120mtmtmmmmt1mm1mmtt10mm0mm0mm0mmt01tm0mmmm01mtmmmttt01mmm01mmmt01mmtmm1m0m1mmtt01mm1mm1m0mmt01mm1mm0mmttt01mmm01mmmt0mm1m0mmt0mmmttttmtmtm1mmttttm011mmmm1t1mmm00m1mmmt1tmm0tmmtmm1m0m1mmtt1mtt0mmmm1mm1t1mmm0tmmmtttt1m0mm1mm1m0mmt1m0mm1m0mmt1tmm0mtmmt1m0mm1m0mmttt1m0mm1m0mmt1m0mm0mmt1mtmtmmmtttttmtmmtm0tmmmttt00tmmmmm0tmt00tm0tmtmmmtmmmmtmmt0mm0tmmmttt0mtmm0mm0tmmmt0mmmtttmmmmtrttttmmtt00tmmmm0tm0tm0t0tm0tm0u0mmmmtm0t0u0mmmmmu0mmmmtm0u0mmmmmmmu0tmmmmmtm0tm0tm0tm0t0ummmmummmtm0ummmmmmmmmutttmmmmtmmutt11mmm1tm0mmmtt1mmmmtm1mmttt00ummm0tmt00ummmtmt00tm0ummmmmmmmmmmmmmtt0tm0mmtt0mtmmmm0mt0mmmt0mm0m0mtmmttt0mm0mmt0mtmm0mmttmm0mmttttmttm0mmmttm0mtmt0mmmtm0mmttt0mtm0mm00tmmmtmm0mtt0mm00mmm0mttt0mmm0m0mmttmmmt0tmmm0mtmmttt0mtmm0mmt0mm0mmtt0mmm0mmttttmtmmttmmrt0tmtmmtmt0mm0tm0m0mt0m0mttmtm0mtrmmmrmmmrmmmt0mrmmm0tmmrmmmtm0t0tm0rmmmtm0t0tmrmmmm0rmmmtmrmmmmmrt0m0mtmmmmmtm0tm0tm0tm0trt0mt0mmmmmmrt0mt0mmmmmmmmmmt0mrtt0m1m0mtmmmmmmmtmmmtttmmmtmmtttmmmmttmmmm"
theorem cC073 : scC07.run [] [qC0750] tC073 (root false 36) = true := by decide +kernel

end AK
