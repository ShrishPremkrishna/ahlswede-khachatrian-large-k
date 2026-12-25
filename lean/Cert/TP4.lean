import Cert.TP0

/-! # The search tree of box P, part 4, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aP40 : Tr := tieT% scP 6 0 "FABCDEDCmAmmECmAmmFCmAmmABCmFmCAmmmmCmBmDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmEmFmAmBmmECmFmAmBmmFCmAmBmmABCmACmmBmmmCmBmCmABDmEmCmmDmEmFmCmmBDmEmFmCmmDmEmFmCmmEEEDmFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmCmAmBmmmmmmDDDEEmFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmCmAmBmmmmmmmDECCCAmBmDmEmFmCAmBmDmEmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCmmAmBmDmEmFmAmBmDmDAmBmmmmmmmmBBBCCmAmFmCmAmFmCmDmmmmmmAAABCCmBmFmCmBmFmCmDmmmmmmmFFFACBDEDmEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmCmAmBmmmmmmmmmmm"
noncomputable def fP40a : Tr × Tr := (tieT% scP 6 1 "CDBEmmmmm", tieT% scP 6 2 "m")
noncomputable def fP40b : Tr × Tr := (tieT% scP 6 3 "CDAEmmmmm", tieT% scP 6 4 "m")
noncomputable def fP40c : Tr × Tr := (tieT% scP 6 5 "ABFmmmm", tieT% scP 6 6 "m")
noncomputable def fP40d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP40e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP40f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP40 : zP40.run scP [] aP40 [fP40a, fP40b, fP40c, fP40d, fP40e, fP40f] = true := by decide +kernel
theorem sP40 : zP40.trans qP40 = true := by decide +kernel

noncomputable def aP41 : Tr := tieT% scP 4 0 "ABCDBmAmCmDmBmAmCmDmBmAmCmDmBmAmCmmmDmmBBBCDmmmmmmAAABCDCmBmDmCmBmDmAmmmmmmmm"
noncomputable def fP41a : Tr × Tr := (tieT% scP 4 1 "BmCmm", tieT% scP 4 2 "m")
noncomputable def fP41b : Tr × Tr := (tieT% scP 4 3 "AmCmm", tieT% scP 4 4 "m")
noncomputable def fP41c : Tr × Tr := (tieT% scP 4 5 "ADmmDmm", tieT% scP 4 6 "m")
noncomputable def fP41d : Tr × Tr := (tieT% scP 4 7 "ACmmCmm", tieT% scP 4 8 "m")
theorem rP41 : zP41.run scP [] aP41 [fP41a, fP41b, fP41c, fP41d] = true := by decide +kernel
theorem sP41 : zP41.trans qP41 = true := by decide +kernel

noncomputable def aP42 : Tr := tieT% scP 4 0 "ABCDAmCmBmDmAmCmBmDmBCmAmmACmDmAmCmBDmCmmmCmDmBCmAmmCAmmABDmCmmDmCmmDmBmCmmCmDDAmBmCmDAmBmCmDBmCmAmBmACmmCmmAmBmCmAmmmmmCCCDAmDmBmAmBmDmCAmBmDmABmmBmDmABmmBmmAmBmAmDmBDmCmmmDDAmBmDAmBmCDAmBmAmBmAmmmmmmmmmmCDBAmCmDmBAmBCmDmAmBCmDmAmCmDmAmmmmmmBDBCmAmDBCmAmDDmmmmmmmmmAAACDCmDmBCmBmDmBmCmBmDmBmCmAmmBBCmDmBAmmmmmBmmCCCBDDmBmBmDmBmADmCmmmmmmmmmmm"
noncomputable def fP42a : Tr × Tr := (tieT% scP 4 1 "CDmDmmCDmmm", tieT% scP 4 2 "m")
noncomputable def fP42b : Tr × Tr := (tieT% scP 4 3 "CADmmmADCmmCDmmmm", tieT% scP 4 4 "m")
noncomputable def fP42c : Tr × Tr := (tieT% scP 4 5 "BmADmmm", tieT% scP 4 6 "m")
noncomputable def fP42d : Tr × Tr := (tieT% scP 4 7 "ACmCmmCBmmBmm", tieT% scP 4 8 "m")
theorem rP42 : zP42.run scP [] aP42 [fP42a, fP42b, fP42c, fP42d] = true := by decide +kernel
theorem sP42 : zP42.trans qP42 = true := by decide +kernel

noncomputable def aP43 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP43a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP43b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP43c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP43 : zP43.run scP [] aP43 [fP43a, fP43b, fP43c] = true := by decide +kernel
theorem sP43 : zP43.trans qP43 = true := by decide +kernel

noncomputable def aP44 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP44a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP44b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP44c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP44 : zP44.run scP [] aP44 [fP44a, fP44b, fP44c] = true := by decide +kernel
theorem sP44 : zP44.trans qP44 = true := by decide +kernel

noncomputable def aP45 : Tr := tieT% scP 4 0 "DABCDmABCmDmCAmmmmCmBmDmABCmDmCAmmmmCmBmDmABCmDmCmmCmAmDmCmmCmBAmBmCmDmmDmCAmmABDmmCDmmDmmBCDmmDmmDmCmAmmCCAmBmDmCADmmBDmmDmCDAmBmmAmBmDAmBmmAmBmDCAmmmCmmADmmBDmmDmDAmBmCmmmAmBmDmDAmBmDmCmmmAmBmDmDAmBmDmCAmmmmDAmBmDmCAmmmmCCmBBAmDmCmDmAmDmCmBAmDmCmBAmDmmmmmmBCDmAmBCDmAmBCDmAmBCAmDmDmmDmmmmmmmmmAAABCCmBmDmCmBmDmCmDmBmDmCmABmDmmmCDmBmCDmBmCDmBmACBmDmDmmDmmmmmmCmmBCmmmBCmmmBCmmmDDDACBAmBmCmAmBmCmACmmBCmmCCmDmmDACBmmmBCmmCDmCmAmmCDAmmAmmmCAmBmDCmmmmCmBAmBCmAmBBAmCmDCmAmCmmmCmAmDmmmmmmAAABCCmBmCmBmABmCmDCmBmCmmmCmBmDmmmmmmmACBmmmmACBmmmmACBmmmm"
noncomputable def fP45a : Tr × Tr := (tieT% scP 4 1 "CDBmmmCBmmm", tieT% scP 4 2 "BDmmm")
noncomputable def fP45b : Tr × Tr := (tieT% scP 4 3 "CDAmmmCAmmm", tieT% scP 4 4 "ADmmm")
noncomputable def fP45c : Tr × Tr := (tieT% scP 4 5 "DAmmABmmm", tieT% scP 4 6 "DAmmm")
noncomputable def fP45d : Tr × Tr := (tieT% scP 4 7 "CmABmmm", tieT% scP 4 8 "CAmmm")
theorem rP45 : zP45.run scP [] aP45 [fP45a, fP45b, fP45c, fP45d] = true := by decide +kernel
theorem sP45 : zP45.trans qP45 = true := by decide +kernel

noncomputable def aP46 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP46a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP46b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP46c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP46 : zP46.run scP [] aP46 [fP46a, fP46b, fP46c] = true := by decide +kernel

noncomputable def aP47 : Tr := tieT% scP 4 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP47a : Tr × Tr := (tieT% scP 4 1 "BmCmm", tieT% scP 4 2 "m")
noncomputable def fP47b : Tr × Tr := (tieT% scP 4 3 "m", tieT% scP 4 4 "m")
noncomputable def fP47c : Tr × Tr := (tieT% scP 4 5 "m", tieT% scP 4 6 "m")
noncomputable def fP47d : Tr × Tr := (tieT% scP 4 7 "ABAmCmmCmmAAABBmBmCCmCmBmCmABmCmq0;mmmmmm", tieT% scP 4 8 "Amm")
theorem rP47 : zP47.run scP [zP46] aP47 [fP47a, fP47b, fP47c, fP47d] = true := by decide +kernel
theorem sP47 : zP47.trans qP47 = true := by decide +kernel

noncomputable def aP48 : Tr := tieT% scP 6 0 "ABDEFBmFmAmDmEmBmFmAmDmEmBmFmCCmCmCmADmmDmEmDmEmmmmmmmm"
noncomputable def fP48a : Tr × Tr := (tieT% scP 6 1 "FEmmm", tieT% scP 6 2 "m")
noncomputable def fP48b : Tr × Tr := (tieT% scP 6 3 "EDmmm", tieT% scP 6 4 "m")
noncomputable def fP48c : Tr × Tr := (tieT% scP 6 5 "ADmmm", tieT% scP 6 6 "m")
noncomputable def fP48d : Tr × Tr := (tieT% scP 6 7 "EBmmm", tieT% scP 6 8 "m")
noncomputable def fP48e : Tr × Tr := (tieT% scP 6 9 "Fmm", tieT% scP 6 10 "m")
noncomputable def fP48f : Tr × Tr := (tieT% scP 6 11 "Emm", tieT% scP 6 12 "m")
theorem rP48 : zP48.run scP [] aP48 [fP48a, fP48b, fP48c, fP48d, fP48e, fP48f] = true := by decide +kernel
theorem sP48 : zP48.trans qP48 = true := by decide +kernel

noncomputable def aP49 : Tr := tieT% scP 6 0 "CEFABECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmEFmAmmABmmBmFmDEmmmmmmCmBBAmEmFmCmBAmEmFmCmEmFmBmmmmmBCmAABmEmFmCmABmEmFmCmEmFmAmmmmmmFFFABDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmmmEEEABDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmmmCCCAFEBAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmBmEmEAmBmmmmmmmmmm"
noncomputable def fP49a : Tr × Tr := (tieT% scP 6 1 "CFEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP49b : Tr × Tr := (tieT% scP 6 3 "CEFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP49c : Tr × Tr := (tieT% scP 6 5 "ABEmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP49d : Tr × Tr := (tieT% scP 6 7 "CEABEmAmmmmFmmCAFBEEmAmmmmmmm", tieT% scP 6 8 "EFAmmmm")
noncomputable def fP49e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP49f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP49 : zP49.run scP [] aP49 [fP49a, fP49b, fP49c, fP49d, fP49e, fP49f] = true := by decide +kernel
theorem sP49 : zP49.trans qP49 = true := by decide +kernel

noncomputable def aP50 : Tr := tieT% scP 6 0 "ABCEFECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmFmCmmCmBAmDmBmCmFmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmEFmAmmABmmBmFmDEmmmmmmFFFDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmEEEDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmEFCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCFmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmEmBmEAmBmmmmmmmmBBBCFCmAmFmCmAmFmCmEEmEmEmFmBmmmmmmmmAAABCFCmBmFmCmBmFmCmEEmEmEmFmAmmmmmmmmm"
noncomputable def fP50a : Tr × Tr := (tieT% scP 6 1 "CFEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP50b : Tr × Tr := (tieT% scP 6 3 "CFEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP50c : Tr × Tr := (tieT% scP 6 5 "ABEmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP50d : Tr × Tr := (tieT% scP 6 7 "ABCEEmAmmFmmEFCEmAmmmmmEmmEmm", tieT% scP 6 8 "Amm")
noncomputable def fP50e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP50f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP50 : zP50.run scP [] aP50 [fP50a, fP50b, fP50c, fP50d, fP50e, fP50f] = true := by decide +kernel
theorem sP50 : zP50.trans qP50 = true := by decide +kernel

noncomputable def aP51 : Tr := tieT% scP 6 0 "ABCEFECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmFmmDDDAmBmCmCmEFmAmmABmmBmFmDEmmmmmmFFFDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmEEEDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmEFCCCAmFmBmEmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmFmBmEmAmBmEmEAmBmmmmmmmmBBBCFCmAmFmCmAmFmCmEmmmmmmmAAABCECmBmEmCmBmEmCmFmmmmmmmm"
noncomputable def fP51a : Tr × Tr := (tieT% scP 6 1 "CEFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP51b : Tr × Tr := (tieT% scP 6 3 "CEFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP51c : Tr × Tr := (tieT% scP 6 5 "ABEmmmm", tieT% scP 6 6 "m")
noncomputable def fP51d : Tr × Tr := (tieT% scP 6 7 "ABCEEmAmmFmmEFCFmAmmmmmEmmEmm", tieT% scP 6 8 "Amm")
noncomputable def fP51e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP51f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP51 : zP51.run scP [] aP51 [fP51a, fP51b, fP51c, fP51d, fP51e, fP51f] = true := by decide +kernel
theorem sP51 : zP51.trans qP51 = true := by decide +kernel

end AK
