import Cert.TP0

/-! # The search tree of box P, part 5, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aP52 : Tr := tieT% scP 5 0 "ABCmmmm"
noncomputable def fP52a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP52b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP52c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP52d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP52e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP52 : zP52.run scP [] aP52 [fP52a, fP52b, fP52c, fP52d, fP52e] = true := by decide +kernel
theorem sP52 : zP52.trans qP52 = true := by decide +kernel

noncomputable def aP53 : Tr := tieT% scP 5 0 "AEBmmmm"
noncomputable def fP53a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP53b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP53c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP53d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP53e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP53 : zP53.run scP [] aP53 [fP53a, fP53b, fP53c, fP53d, fP53e] = true := by decide +kernel
theorem sP53 : zP53.trans qP53 = true := by decide +kernel

noncomputable def aP54 : Tr := tieT% scP 5 0 "AEBAmAmCCmEmCmEmBmCmEmBmDmmmCmmCDmmmm"
noncomputable def fP54a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP54b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP54c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP54d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP54e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP54 : zP54.run scP [] aP54 [fP54a, fP54b, fP54c, fP54d, fP54e] = true := by decide +kernel
theorem sP54 : zP54.trans qP54 = true := by decide +kernel

noncomputable def aP55 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmEDmmmmmmm"
noncomputable def fP55a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP55b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP55c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP55d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP55e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP55 : zP55.run scP [] aP55 [fP55a, fP55b, fP55c, fP55d, fP55e] = true := by decide +kernel
theorem sP55 : zP55.trans qP55 = true := by decide +kernel

noncomputable def aP56 : Tr := tieT% scP 5 0 "ABCmmmm"
noncomputable def fP56a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP56b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP56c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP56d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP56e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP56 : zP56.run scP [] aP56 [fP56a, fP56b, fP56c, fP56d, fP56e] = true := by decide +kernel
theorem sP56 : zP56.trans qP56 = true := by decide +kernel

noncomputable def aP57 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmDCmmmmmmm"
noncomputable def fP57a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP57b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP57c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP57d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP57e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP57 : zP57.run scP [] aP57 [fP57a, fP57b, fP57c, fP57d, fP57e] = true := by decide +kernel
theorem sP57 : zP57.trans qP57 = true := by decide +kernel

noncomputable def aP58 : Tr := tieT% scP 5 0 "ABEAmAmCDmmmDmmBBBAmEDmmmmmmm"
noncomputable def fP58a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP58b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP58c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP58d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP58e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP58 : zP58.run scP [] aP58 [fP58a, fP58b, fP58c, fP58d, fP58e] = true := by decide +kernel
theorem sP58 : zP58.trans qP58 = true := by decide +kernel

noncomputable def aP59 : Tr := tieT% scP 5 0 "ABCmmmm"
noncomputable def fP59a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP59b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP59c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP59d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP59e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP59 : zP59.run scP [] aP59 [fP59a, fP59b, fP59c, fP59d, fP59e] = true := by decide +kernel
theorem sP59 : zP59.trans qP59 = true := by decide +kernel

noncomputable def aP60 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP60a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP60b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP60c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP60d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP60e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP60 : zP60.run scP [] aP60 [fP60a, fP60b, fP60c, fP60d, fP60e] = true := by decide +kernel
theorem sP60 : zP60.trans qP60 = true := by decide +kernel

noncomputable def aP61 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP61a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP61b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP61c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP61d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP61e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP61 : zP61.run scP [] aP61 [fP61a, fP61b, fP61c, fP61d, fP61e] = true := by decide +kernel
theorem sP61 : zP61.trans qP61 = true := by decide +kernel

noncomputable def aP62 : Tr := tieT% scP 3 0 "ABmmm"
noncomputable def fP62a : Tr × Tr := (tieT% scP 3 1 "Bmm", tieT% scP 3 2 "m")
noncomputable def fP62b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP62c : Tr × Tr := (tieT% scP 3 5 "ABmmm", tieT% scP 3 6 "m")
theorem rP62 : zP62.run scP [] aP62 [fP62a, fP62b, fP62c] = true := by decide +kernel
theorem sP62 : zP62.trans qP62 = true := by decide +kernel

noncomputable def aP63 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP63a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP63b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP63c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP63 : zP63.run scP [] aP63 [fP63a, fP63b, fP63c] = true := by decide +kernel
theorem sP63 : zP63.trans qP63 = true := by decide +kernel

noncomputable def aP64 : Tr := tieT% scP 5 0 "Amm"
noncomputable def fP64a : Tr × Tr := (tieT% scP 5 1 "m", tieT% scP 5 2 "m")
noncomputable def fP64b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP64c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP64d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP64e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP64 : zP64.run scP [] aP64 [fP64a, fP64b, fP64c, fP64d, fP64e] = true := by decide +kernel
theorem sP64 : zP64.trans qP64 = true := by decide +kernel

noncomputable def aP65 : Tr := tieT% scP 5 0 "ADBAmAmCCmDmCmDmBmCmDmBmEmmmCmmCDDAmCmDAmCmBmmmmmmm"
noncomputable def fP65a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP65b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP65c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP65d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP65e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP65 : zP65.run scP [] aP65 [fP65a, fP65b, fP65c, fP65d, fP65e] = true := by decide +kernel
theorem sP65 : zP65.trans qP65 = true := by decide +kernel

noncomputable def aP66 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP66a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP66b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP66c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP66d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP66e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP66 : zP66.run scP [] aP66 [fP66a, fP66b, fP66c, fP66d, fP66e] = true := by decide +kernel
theorem sP66 : zP66.trans qP66 = true := by decide +kernel

noncomputable def aP67 : Tr := tieT% scP 5 0 "Amm"
noncomputable def fP67a : Tr × Tr := (tieT% scP 5 1 "m", tieT% scP 5 2 "m")
noncomputable def fP67b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP67c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP67d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP67e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP67 : zP67.run scP [] aP67 [fP67a, fP67b, fP67c, fP67d, fP67e] = true := by decide +kernel
theorem sP67 : zP67.trans qP67 = true := by decide +kernel

noncomputable def aP68 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmDCmmmmmmm"
noncomputable def fP68a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP68b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP68c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP68d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP68e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP68 : zP68.run scP [] aP68 [fP68a, fP68b, fP68c, fP68d, fP68e] = true := by decide +kernel
theorem sP68 : zP68.trans qP68 = true := by decide +kernel

noncomputable def aP69 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP69a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP69b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP69c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP69d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP69e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP69 : zP69.run scP [] aP69 [fP69a, fP69b, fP69c, fP69d, fP69e] = true := by decide +kernel
theorem sP69 : zP69.trans qP69 = true := by decide +kernel

noncomputable def aP70 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmm"
noncomputable def fP70a : Tr × Tr := (tieT% scP 3 1 "Bmm", tieT% scP 3 2 "m")
noncomputable def fP70b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP70c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP70 : zP70.run scP [] aP70 [fP70a, fP70b, fP70c] = true := by decide +kernel
theorem sP70 : zP70.trans qP70 = true := by decide +kernel

noncomputable def aP71 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmm"
noncomputable def fP71a : Tr × Tr := (tieT% scP 3 1 "Bmm", tieT% scP 3 2 "m")
noncomputable def fP71b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP71c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP71 : zP71.run scP [] aP71 [fP71a, fP71b, fP71c] = true := by decide +kernel
theorem sP71 : zP71.trans qP71 = true := by decide +kernel

noncomputable def aP72 : Tr := tieT% scP 5 0 "Amm"
noncomputable def fP72a : Tr × Tr := (tieT% scP 5 1 "m", tieT% scP 5 2 "m")
noncomputable def fP72b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP72c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP72d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP72e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP72 : zP72.run scP [] aP72 [fP72a, fP72b, fP72c, fP72d, fP72e] = true := by decide +kernel
theorem sP72 : zP72.trans qP72 = true := by decide +kernel

noncomputable def aP73 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP73a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP73b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP73c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP73d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP73e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP73 : zP73.run scP [] aP73 [fP73a, fP73b, fP73c, fP73d, fP73e] = true := by decide +kernel
theorem sP73 : zP73.trans qP73 = true := by decide +kernel

noncomputable def aP74 : Tr := tieT% scP 5 0 "ABCAmAmECmEmCmEmBmCmEmBmDmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP74a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP74b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP74c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP74d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP74e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP74 : zP74.run scP [] aP74 [fP74a, fP74b, fP74c, fP74d, fP74e] = true := by decide +kernel
theorem sP74 : zP74.trans qP74 = true := by decide +kernel

noncomputable def aP75 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP75a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP75 : zP75.run scP [] aP75 [fP75a] = true := by decide +kernel
theorem sP75 : zP75.trans qP75 = true := by decide +kernel

noncomputable def aP76 : Tr := tieT% scP 5 0 "ABCAmAmDEEmEmCmDmCmDmBmEmCmBmDmAmEmCmBmDmAmmmEmmEAmCCEmBmAmCEmBmDmmmmmmBBBAmCEmmEmmmmmAAAABmmmmmm"
noncomputable def fP76a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP76b : Tr × Tr := (tieT% scP 5 3 "EACmmmm", tieT% scP 5 4 "m")
noncomputable def fP76c : Tr × Tr := (tieT% scP 5 5 "EmAmm", tieT% scP 5 6 "m")
noncomputable def fP76d : Tr × Tr := (tieT% scP 5 7 "EmAmm", tieT% scP 5 8 "m")
noncomputable def fP76e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP76 : zP76.run scP [] aP76 [fP76a, fP76b, fP76c, fP76d, fP76e] = true := by decide +kernel
theorem sP76 : zP76.trans qP76 = true := by decide +kernel

noncomputable def aP77 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEEmEmEmAmDmCmBmEmAmmmEmmDAmCCDmBmAmCDmBmEmmmmmmBBBAmCDmmmmmmm"
noncomputable def fP77a : Tr × Tr := (tieT% scP 5 1 "DCmmm", tieT% scP 5 2 "m")
noncomputable def fP77b : Tr × Tr := (tieT% scP 5 3 "DACmmmm", tieT% scP 5 4 "m")
noncomputable def fP77c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP77d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP77e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP77 : zP77.run scP [] aP77 [fP77a, fP77b, fP77c, fP77d, fP77e] = true := by decide +kernel
theorem sP77 : zP77.trans qP77 = true := by decide +kernel

noncomputable def aP78 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEEmEmEmAmCmDmBmEmAmmmDDCmBmDCmBmEmmmmmDEmmmBBBAmCDmmmmmmm"
noncomputable def fP78a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP78b : Tr × Tr := (tieT% scP 5 3 "CADmmmm", tieT% scP 5 4 "m")
noncomputable def fP78c : Tr × Tr := (tieT% scP 5 5 "AEmmm", tieT% scP 5 6 "m")
noncomputable def fP78d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP78e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP78 : zP78.run scP [] aP78 [fP78a, fP78b, fP78c, fP78d, fP78e] = true := by decide +kernel
theorem sP78 : zP78.trans qP78 = true := by decide +kernel

noncomputable def aP79 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP79a : Tr × Tr := (tieT% scP 2 1 "Bmm", tieT% scP 2 2 "m")
noncomputable def fP79b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP79 : zP79.run scP [] aP79 [fP79a, fP79b] = true := by decide +kernel
theorem sP79 : zP79.trans qP79 = true := by decide +kernel

noncomputable def aP80 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP80a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP80b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP80c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP80 : zP80.run scP [] aP80 [fP80a, fP80b, fP80c] = true := by decide +kernel
theorem sP80 : zP80.trans qP80 = true := by decide +kernel

noncomputable def aP81 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP81a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP81b : Tr × Tr := (tieT% scP 5 3 "CADmmmm", tieT% scP 5 4 "m")
noncomputable def fP81c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP81d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP81e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP81 : zP81.run scP [] aP81 [fP81a, fP81b, fP81c, fP81d, fP81e] = true := by decide +kernel
theorem sP81 : zP81.trans qP81 = true := by decide +kernel

noncomputable def aP82 : Tr := tieT% scP 5 0 "ABCmmmm"
noncomputable def fP82a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP82b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP82c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP82d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP82e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP82 : zP82.run scP [] aP82 [fP82a, fP82b, fP82c, fP82d, fP82e] = true := by decide +kernel
theorem sP82 : zP82.trans qP82 = true := by decide +kernel

noncomputable def aP83 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP83a : Tr × Tr := (tieT% scP 5 1 "DCmmm", tieT% scP 5 2 "m")
noncomputable def fP83b : Tr × Tr := (tieT% scP 5 3 "DACmmmm", tieT% scP 5 4 "m")
noncomputable def fP83c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP83d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP83e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP83 : zP83.run scP [] aP83 [fP83a, fP83b, fP83c, fP83d, fP83e] = true := by decide +kernel
theorem sP83 : zP83.trans qP83 = true := by decide +kernel

noncomputable def aP84 : Tr := tieT% scP 5 0 "ADBmmmm"
noncomputable def fP84a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP84b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP84c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP84d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP84e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP84 : zP84.run scP [] aP84 [fP84a, fP84b, fP84c, fP84d, fP84e] = true := by decide +kernel
theorem sP84 : zP84.trans qP84 = true := by decide +kernel

noncomputable def aP85 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP85a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP85 : zP85.run scP [] aP85 [fP85a] = true := by decide +kernel
theorem sP85 : zP85.trans qP85 = true := by decide +kernel

noncomputable def aP86 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP86a : Tr × Tr := (tieT% scP 2 1 "Bmm", tieT% scP 2 2 "m")
noncomputable def fP86b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP86 : zP86.run scP [] aP86 [fP86a, fP86b] = true := by decide +kernel
theorem sP86 : zP86.trans qP86 = true := by decide +kernel

noncomputable def aP87 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP87a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP87b : Tr × Tr := (tieT% scP 5 3 "EACmmmm", tieT% scP 5 4 "m")
noncomputable def fP87c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP87d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP87e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP87 : zP87.run scP [] aP87 [fP87a, fP87b, fP87c, fP87d, fP87e] = true := by decide +kernel
theorem sP87 : zP87.trans qP87 = true := by decide +kernel

noncomputable def aP88 : Tr := tieT% scP 5 0 "ADBmmmm"
noncomputable def fP88a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP88b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP88c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP88d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP88e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP88 : zP88.run scP [] aP88 [fP88a, fP88b, fP88c, fP88d, fP88e] = true := by decide +kernel
theorem sP88 : zP88.trans qP88 = true := by decide +kernel

noncomputable def aP89 : Tr := tieT% scP 2 0 "Amm"
noncomputable def fP89a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP89b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP89 : zP89.run scP [] aP89 [fP89a, fP89b] = true := by decide +kernel
theorem sP89 : zP89.trans qP89 = true := by decide +kernel

noncomputable def aP90 : Tr := tieT% scP 2 0 "Amm"
noncomputable def fP90a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP90b : Tr × Tr := (tieT% scP 2 3 "Amm", tieT% scP 2 4 "m")
theorem rP90 : zP90.run scP [] aP90 [fP90a, fP90b] = true := by decide +kernel
theorem sP90 : zP90.trans qP90 = true := by decide +kernel

noncomputable def aP91 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP91a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP91b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP91 : zP91.run scP [] aP91 [fP91a, fP91b] = true := by decide +kernel
theorem sP91 : zP91.trans qP91 = true := by decide +kernel

noncomputable def aP92 : Tr := tieT% scP 2 0 "Amm"
noncomputable def fP92a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP92b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP92 : zP92.run scP [] aP92 [fP92a, fP92b] = true := by decide +kernel
theorem sP92 : zP92.trans qP92 = true := by decide +kernel

noncomputable def aP93 : Tr := tieT% scP 1 0 "AAmAmAmAmAAmmmm"
noncomputable def fP93a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP93 : zP93.run scP [] aP93 [fP93a] = true := by decide +kernel
theorem sP93 : zP93.trans qP93 = true := by decide +kernel

noncomputable def aP94 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP94a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP94b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP94 : zP94.run scP [] aP94 [fP94a, fP94b] = true := by decide +kernel

noncomputable def aP95 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP95a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP95b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP95 : zP95.run scP [] aP95 [fP95a, fP95b] = true := by decide +kernel

noncomputable def aP96 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP96a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP96 : zP96.run scP [] aP96 [fP96a] = true := by decide +kernel

noncomputable def aP97 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP97a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP97 : zP97.run scP [] aP97 [fP97a] = true := by decide +kernel

noncomputable def aP98 : Tr := tieT% scP 2 0 "ABAmAmBmBmBmAmABmBmmBAmmAABmBAmAmAAAmsmmmmmmBAmBmmAmmBABmmmmBBAmBAmABmmABBmAmBmBBAmAmABmBmmABmBAmBmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmmBBmAmBmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmBsmmmmmmBBmmmABABBmBmAmAmAAAmsmmmmmst0tmmmm0BmtAm0tBmtAmtBmtmmmmmmmmmBBmAmmABmBmmAmBmBBmmmABBBAmAmAAAmsmtttt00mtmm0BmBmttt0m0mmmmmm0mm0mmmmmmmABmBmmABmBBmmmAABAmsmtt0mttt00mtBttmmmmmq0;mmmmmmBBBAmsmtt0mtt0mq1;mmmmmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmtt0mtt0mtt0mtt0mtt0mtt0mttmmmmmmmmmmmmmmmmsmtt0mtt0mq1;mmmmmAmsmtt0mtt0mq2;mmmmmAmsmtt0mtt0mq2;mmmmmBmmmAmAmAAAmsmtt0mtt0mttBq3;mmmmmmmmmmmBAmBAmsmmmmmBBABmBmmmABAmmBBAABmAmAmmmAmBmBmBAmAmmmmAAmmmBmBBAmAmBmBmBAmAmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmmmmBABAAsmmmmmmmmAmAmAmAAmmmmmAAAABBmBmBmBmBmAmmBBBBAmmmmmmmmmm"
noncomputable def fP98a : Tr × Tr := (tieT% scP 2 1 "BmBmm", tieT% scP 2 2 "m")
noncomputable def fP98b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "Amm")
theorem rP98 : zP98.run scP [zP94, zP95, zP96, zP97] aP98 [fP98a, fP98b] = true := by decide +kernel
theorem sP98 : zP98.trans qP98 = true := by decide +kernel

noncomputable def aP99 : Tr := tieT% scP 1 0 "AAmAmAmAmAAmmmm"
noncomputable def fP99a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP99 : zP99.run scP [] aP99 [fP99a] = true := by decide +kernel
theorem sP99 : zP99.trans qP99 = true := by decide +kernel

noncomputable def aP100 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP100a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP100b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP100 : zP100.run scP [] aP100 [fP100a, fP100b] = true := by decide +kernel

noncomputable def aP101 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP101a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP101b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP101 : zP101.run scP [] aP101 [fP101a, fP101b] = true := by decide +kernel

noncomputable def aP102 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP102a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP102 : zP102.run scP [] aP102 [fP102a] = true := by decide +kernel

noncomputable def aP103 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP103a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP103 : zP103.run scP [] aP103 [fP103a] = true := by decide +kernel

noncomputable def aP104 : Tr := tieT% scP 2 0 "ABAmAmBmBmBmAmABmBmmBAmmAABmBAmAmAAAmsmmmmmmBAmBmmAmmBABmmmmBBAmBAmABmmABBmAmBmBBAmAmABmBmmABmBABmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmBsmmmmsmmmmmBBmmmABABBmBmAmAmAAAmsmmmmmst0tmmmm0BmtAm0tBmtAmtBmtmmmmmmmmmBBmAmmABmBmmAmBmBBmmmABBBAmAmAAAmsmtttt00mtmm0BmBmttt0m0mmmmmm0mm0mmmmmmmABmBmmABmBBmmmAABAmsmtt0mttt00mtBttmmmmmq0;mmmmmmBBBAmsmtt0mtt0mq1;mmmmmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmtt0mtt0mtt0mtt0mtt0mtt0mttmmmmmmmmmmmmmmmmsmtt0mtt0mq1;mmmmmAmsmtt0mtt0mq2;mmmmmAmsmtt0mtt0mq2;mmmmmBmBBABBmAmsmtt0mttt0mq0;mmmmmmmmmmmAmAmAAAmsmtt0mtt0mttBq3;mmmmmmmmmmmBAmBAmsmmmmmBBABmBmmmABABmmmBBAABmABmmAmmmAmBmBmBAmAmmmmAAmmmBmBBAmAmBmBmBAmAmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmmmmBABAAsmmmmmmmmAmAmAmAAmmmmmAAAABBmBmBmBmBmAmmBBBBAmmmmmmmmmm"
noncomputable def fP104a : Tr × Tr := (tieT% scP 2 1 "BmBmm", tieT% scP 2 2 "m")
noncomputable def fP104b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "Amm")
theorem rP104 : zP104.run scP [zP100, zP101, zP102, zP103] aP104 [fP104a, fP104b] = true := by decide +kernel
theorem sP104 : zP104.trans qP104 = true := by decide +kernel

noncomputable def aP105 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP105a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP105 : zP105.run scP [] aP105 [fP105a] = true := by decide +kernel

noncomputable def aP106 : Tr := tieT% scP 1 0 "AAmAmAmAmAAAmAmAAAmsmtt0mtt0mq0;mmmmmmmmmm"
noncomputable def fP106a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP106 : zP106.run scP [zP105] aP106 [fP106a] = true := by decide +kernel
theorem sP106 : zP106.trans qP106 = true := by decide +kernel

noncomputable def aP107 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP107a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP107 : zP107.run scP [] aP107 [fP107a] = true := by decide +kernel

noncomputable def aP108 : Tr := tieT% scP 1 0 "AAmAmAmAmAAAmAmAAAmsmtt0mtt0mq0;mmmmmmmAmAmmAAmmmm"
noncomputable def fP108a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP108 : zP108.run scP [zP107] aP108 [fP108a] = true := by decide +kernel
theorem sP108 : zP108.trans qP108 = true := by decide +kernel

noncomputable def aP109 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP109a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP109 : zP109.run scP [] aP109 [fP109a] = true := by decide +kernel
theorem sP109 : zP109.trans qP109 = true := by decide +kernel

noncomputable def aP110 : Tr := tieT% scP 1 0 "AAmAmAmAmAAmmmm"
noncomputable def fP110a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP110 : zP110.run scP [] aP110 [fP110a] = true := by decide +kernel
theorem sP110 : zP110.trans qP110 = true := by decide +kernel

noncomputable def aP111 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP111a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP111b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP111 : zP111.run scP [] aP111 [fP111a, fP111b] = true := by decide +kernel

noncomputable def aP112 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP112a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP112b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP112 : zP112.run scP [] aP112 [fP112a, fP112b] = true := by decide +kernel

noncomputable def aP113 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP113a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP113 : zP113.run scP [] aP113 [fP113a] = true := by decide +kernel

noncomputable def aP114 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP114a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP114 : zP114.run scP [] aP114 [fP114a] = true := by decide +kernel

noncomputable def aP115 : Tr := tieT% scP 2 0 "ABAmAmBmBmBmAmABmBmmBAmmAABmBAmAmAAAmsmmmmmmBAmBmmAmmBABmmmmBBAmBAmABmmABBmAmBmBBAmAmABmBmBAmAmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmmABmsmmmsmmmmmBBmmmABABBmBmAmAmAAAmsmmmmmst0tmmmm0BmtAm0tBmtAmtBmtmmmmmmmmmBBmAmmABmBmmAmsmmmABBBAmAmAAAmsmtttt00mtmm0BmBmttt0m0mmmmmm0mm0mmmmmmmABmBmmABmBBmmmAABAmsmtt0mttt00mtBttmmmmmq0;mmmmmmBBBAmsmtt0mtt0mq1;mmmmmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmtt0mtt0mtt0mtt0mtt0mtt0mttmmmmmmmmmmmmmmmmsmtt0mtt0mq1;mmmmmAmsmtt0mtt0mq2;mmmmmAmsmtt0mtt0mq2;mmmmmBmBBAsmtt0mtt0mq1;mmmmmmmmmAmAmAAAmsmtt0mtt0mttBq3;mmmmmmmmmmmBAmBAmsmmmmmBBABmBmmmABABmABAmmsmmmmmBBAAsmmmmAmBmBmBAmAmmmmAAmmmBmBBAmAmBmBmBAmAmABmABmABmABmABmABmAsmmmsmmmsmmmsmmmsmmmsmmmsmmmsmmmmmmBABAAsmmmmmmmmAmAmAmAAmmmmmAAAABBmBmBmBmBmAmmBBBBAmmmmmmmmmm"
noncomputable def fP115a : Tr × Tr := (tieT% scP 2 1 "BmBmm", tieT% scP 2 2 "m")
noncomputable def fP115b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "Amm")
theorem rP115 : zP115.run scP [zP111, zP112, zP113, zP114] aP115 [fP115a, fP115b] = true := by decide +kernel
theorem sP115 : zP115.trans qP115 = true := by decide +kernel

end AK
