import Cert.TP0

/-! # The search tree of box P, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aP0 : Tr := tieT% scP 6 0 "ABCDEFDmEmFmAmCmBmDmEmFmAmCmBmDmEmFmAmCmBmCmAmmmmmmmm"
noncomputable def fP0a : Tr × Tr := (tieT% scP 6 1 "CDmmm", tieT% scP 6 2 "m")
noncomputable def fP0b : Tr × Tr := (tieT% scP 6 3 "CDmmm", tieT% scP 6 4 "m")
noncomputable def fP0c : Tr × Tr := (tieT% scP 6 5 "ABmmm", tieT% scP 6 6 "m")
noncomputable def fP0d : Tr × Tr := (tieT% scP 6 7 "Cmm", tieT% scP 6 8 "m")
noncomputable def fP0e : Tr × Tr := (tieT% scP 6 9 "Cmm", tieT% scP 6 10 "m")
noncomputable def fP0f : Tr × Tr := (tieT% scP 6 11 "Cmm", tieT% scP 6 12 "m")
theorem rP0 : zP0.run scP [] aP0 [fP0a, fP0b, fP0c, fP0d, fP0e, fP0f] = true := by decide +kernel
theorem sP0 : zP0.trans qP0 = true := by decide +kernel

noncomputable def aP1 : Tr := tieT% scP 6 0 "ABCDEFDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmEmFmAmBmmECmFmAmBmmFCmAmBmmABCmACmmBmmmCmBmCmABDmEmCmmDmEmFmCmmBDmEmFmCmmDmEmFmCmmFFFDmEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmCmAmBmmmmmmEEEFDmFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmCmAmBmmmmmmmDDDEFEmFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmCmAmBmmmmmmmmDEFCCCAmBmDmEmFmCAmBmDmEmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCmmAmBmDmEmFmAmBmDmDAmBmmmmmmmmmBBBCDCmAmDmCmAmDmCmEEmEmDmEmFmmmmmmmmAAABCDCmBmDmCmBmDmCmEEmEmDmEmFmmmmmmmmm"
noncomputable def fP1a : Tr × Tr := (tieT% scP 6 1 "CDBEmmmmm", tieT% scP 6 2 "m")
noncomputable def fP1b : Tr × Tr := (tieT% scP 6 3 "CDAEmmmmm", tieT% scP 6 4 "m")
noncomputable def fP1c : Tr × Tr := (tieT% scP 6 5 "ABDmmmm", tieT% scP 6 6 "m")
noncomputable def fP1d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP1e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP1f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP1 : zP1.run scP [] aP1 [fP1a, fP1b, fP1c, fP1d, fP1e, fP1f] = true := by decide +kernel
theorem sP1 : zP1.trans qP1 = true := by decide +kernel

noncomputable def aP2 : Tr := tieT% scP 6 0 "ABCDEFDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmEmFmAmBmmECmFmAmBmmFCmAmBmmABCmACmmBmmmCmBmCmABFmDmCmmDmEmFmCmmBDmEmFmCmmDmEmFmCmmFFFDmEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmCmAmBmmmmmmEEEFDmFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmCmAmBmmmmmmmDDDEFEmFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmCmAmBmmmmmmmmDEFCCCAmBmDmEmFmCAmBmDmEmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCmmAmBmDmEmFmAmBmEmEAmBmmmmmmmmmBBBCDCmAmDmCmAmDmCmEmmmmmmmAAABCDCmBmDmCmBmDmCmEmmmmmmmm"
noncomputable def fP2a : Tr × Tr := (tieT% scP 6 1 "CDBEmmmmm", tieT% scP 6 2 "m")
noncomputable def fP2b : Tr × Tr := (tieT% scP 6 3 "CDAEmmmmm", tieT% scP 6 4 "m")
noncomputable def fP2c : Tr × Tr := (tieT% scP 6 5 "ABEmmmm", tieT% scP 6 6 "m")
noncomputable def fP2d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP2e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP2f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP2 : zP2.run scP [] aP2 [fP2a, fP2b, fP2c, fP2d, fP2e, fP2f] = true := by decide +kernel
theorem sP2 : zP2.trans qP2 = true := by decide +kernel

noncomputable def aP3 : Tr := tieT% scP 6 0 "ABCDEFDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmAmmECmAmmFCmAmmABCmDmCAmmmmCmBmDCmEmFmAmBmmECmFmAmBmmFCmAmBmmABCmACmmBmmmCmBmCmABDmEmCmmDmEmFmCmmBDmEmFmCmmDmEmFmCmmFFFDmEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmCmAmBmmmmmmEEEFDmFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmCmAmBmmmmmmmDDDEFEmFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmCmAmBmmmmmmmmDEFCCCAmBmDmEmFmCAmBmDmEmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCmmAmBmDmEmFmAmBmDmDAmBmmmmmmmmmBBBCDCmAmDmCmAmDmCmEmmmmmmmAAABCDCmBmDmCmBmDmCmEmmmmmmmm"
noncomputable def fP3a : Tr × Tr := (tieT% scP 6 1 "CDBEmmmmm", tieT% scP 6 2 "m")
noncomputable def fP3b : Tr × Tr := (tieT% scP 6 3 "CDAEmmmmm", tieT% scP 6 4 "m")
noncomputable def fP3c : Tr × Tr := (tieT% scP 6 5 "ABDmmmm", tieT% scP 6 6 "m")
noncomputable def fP3d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP3e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP3f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP3 : zP3.run scP [] aP3 [fP3a, fP3b, fP3c, fP3d, fP3e, fP3f] = true := by decide +kernel
theorem sP3 : zP3.trans qP3 = true := by decide +kernel

noncomputable def aP4 : Tr := tieT% scP 6 0 "ABCDEDmEmAmCmBmDmEmAmCmBmDmEmFFmFmAmCmBmFmCmEmDmFmAmmmmmmmm"
noncomputable def fP4a : Tr × Tr := (tieT% scP 6 1 "CEmmm", tieT% scP 6 2 "m")
noncomputable def fP4b : Tr × Tr := (tieT% scP 6 3 "CEmmm", tieT% scP 6 4 "m")
noncomputable def fP4c : Tr × Tr := (tieT% scP 6 5 "Emm", tieT% scP 6 6 "m")
noncomputable def fP4d : Tr × Tr := (tieT% scP 6 7 "Cmm", tieT% scP 6 8 "m")
noncomputable def fP4e : Tr × Tr := (tieT% scP 6 9 "Cmm", tieT% scP 6 10 "m")
noncomputable def fP4f : Tr × Tr := (tieT% scP 6 11 "AEmmm", tieT% scP 6 12 "m")
theorem rP4 : zP4.run scP [] aP4 [fP4a, fP4b, fP4c, fP4d, fP4e, fP4f] = true := by decide +kernel
theorem sP4 : zP4.trans qP4 = true := by decide +kernel

noncomputable def aP5 : Tr := tieT% scP 6 0 "ABCDEDCmAmmECmAmmAFBCmDmCAmmmmmCmBmDCmAmmECmAmmAFFmBCmDmCAmmmmmCmBmDCmEmAmBmmECmAmBmmFFmFmABCmEmCmmCmAmFmDmCmmCmBAmFmBmCmDmmFmCAmmDEmABmmmEABmmmABCmmFmCAmmmBFmCBmmmFmCmDmmFFFAmBmCmCmDEmAmmABmmBmEmFDmmmmmmEEEFDmAmCmBmFmDmAmCmBmFmDmEACmmCmBmFmDmCmAmBmFmCmmmmmmmDDDFEEmAmCmBmFmEmAmCmBmFmEmDACmmCmBmFmEmCmAmBmFmCmmmmmmmmDECCCAmBmDmEmCAmBmDmEmFFmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCDmmmFFFDmAmBmEmDmAmBmFEmCmmmmmmAmBmDmEmAmBmDmDAmBmmmmmmmmBBBCDCmAmDmCmAmDmCmEEmEmDmEmBmmmmmmmmAAABCDCmBmDmCmBmDmCmEEmEmDmEmAmmmmmmmmm"
noncomputable def fP5a : Tr × Tr := (tieT% scP 6 1 "CDEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP5b : Tr × Tr := (tieT% scP 6 3 "CDEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP5c : Tr × Tr := (tieT% scP 6 5 "ABDmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP5d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP5e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP5f : Tr × Tr := (tieT% scP 6 11 "ABCDDmAmmEmmDECDmAmmmmmDmmDmm", tieT% scP 6 12 "Amm")
theorem rP5 : zP5.run scP [] aP5 [fP5a, fP5b, fP5c, fP5d, fP5e, fP5f] = true := by decide +kernel
theorem sP5 : zP5.trans qP5 = true := by decide +kernel

noncomputable def aP6 : Tr := tieT% scP 6 0 "ABCDEDCmAmmECmAmmAFBCmDmCAmmmmmCmBmDCmAmmECmAmmAFFmBCmDmCAmmmmmCmBmDCmEmAmBmmECmAmBmmFFmFmABCmDmCmmCmAmFmDmCmmCmBAmFmBmCmDmmFmCAmmDEmABmmmEABmmmABCmmFmCAmmmBFmCBmmmFmCmDmmFFFAmBmCmCmDEmAmmABmmBmEmFDmmmmmmEEEFDmAmCmBmFmDmAmCmBmFmDmEACmmCmBmFmDmCmAmBmFmCmmmmmmmDDDFEEmAmCmBmFmEmAmCmBmFmEmDACmmCmBmFmEmCmAmBmFmCmmmmmmmmDECCCAmBmDmEmCAmBmDmEmFFmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCDmmmFFFDmAmBmEmDmAmBmFEmCmmmmmmAmBmDmEmAmBmDmDAmBmmmmmmmmBBBCDCmAmDmCmAmDmCmEEmEmDmEmBmmmmmmmmAAABCDCmBmDmCmBmDmCmEEmEmDmEmAmmmmmmmmm"
noncomputable def fP6a : Tr × Tr := (tieT% scP 6 1 "CDEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP6b : Tr × Tr := (tieT% scP 6 3 "CDEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP6c : Tr × Tr := (tieT% scP 6 5 "ABDmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP6d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP6e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP6f : Tr × Tr := (tieT% scP 6 11 "ABCDDmAmmEmmDECDmAmmmmmDmmDmm", tieT% scP 6 12 "Amm")
theorem rP6 : zP6.run scP [] aP6 [fP6a, fP6b, fP6c, fP6d, fP6e, fP6f] = true := by decide +kernel
theorem sP6 : zP6.trans qP6 = true := by decide +kernel

noncomputable def aP7 : Tr := tieT% scP 6 0 "ABCDEDCmAmmECmAmmAFBCmDmCAmmmmmCmBmDCmAmmECmAmmAFFmBCmDmCAmmmmmCmBmDCmEmAmBmmECmAmBmmFFmFmABCmDmCmmCmAmFmDmCmmCmBAmFmBmCmDmmFmCAmmDEmABmmmEABmmmABCmmFmCAmmmBFmCBmmmFmCmDmmFFFAmBmCmCmDEmAmmABmmBmEmFDmmmmmmEEEFDmAmCmBmFmDmAmCmBmFmDmEACmmCmBmFmDmCmAmBmFmCmmmmmmmDDDFEEmAmCmBmFmEmAmCmBmFmEmDACmmCmBmFmEmCmAmBmFmCmmmmmmmmDECCCAmBmDmEmCAmBmDmEmFFmFmDAmBmmAmBmEmFmDAmBmmAmBmEmFmCDmmmFFFDmAmBmEmDmAmBmFEmCmmmmmmAmBmDmEmAmBmDmDAmBmmmmmmmmBBBCDCmAmDmCmAmDmCmEmmmmmmmAAABCDCmBmDmCmBmDmCmEmmmmmmmm"
noncomputable def fP7a : Tr × Tr := (tieT% scP 6 1 "CDEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP7b : Tr × Tr := (tieT% scP 6 3 "CDEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP7c : Tr × Tr := (tieT% scP 6 5 "ABDmmmm", tieT% scP 6 6 "m")
noncomputable def fP7d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP7e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP7f : Tr × Tr := (tieT% scP 6 11 "ABCDDmAmmEmmDECDmAmmmmmDmmDmm", tieT% scP 6 12 "Amm")
theorem rP7 : zP7.run scP [] aP7 [fP7a, fP7b, fP7c, fP7d, fP7e, fP7f] = true := by decide +kernel
theorem sP7 : zP7.trans qP7 = true := by decide +kernel

noncomputable def aP8 : Tr := tieT% scP 4 0 "ABCADDmBCmDmCAmmmmmBDmmCDmmADDmDmBCmDmCAmmmmmBDmmCDmmDDmDmDmABCmDmCmmCmAmDmCmmCmBAmBmCmDmmDmCAmmABDmmCDmmmBCDmmmDmCmAmmDDDACmmBCmmCCmDmmDACBmmmBCmmCDmCmAmmCDBmmmmCAmBmDCmmmmmmmDCCAmBmDmCADmmBDmmDmCDAmmAmBmDAmBmmAmBmDCAmmmCmmADmmBDmmDmDAmBmCmmmAmBmDmDAmBmDmCmmmAmBmDmDAmBmDmCAmmmmDAmBmDmCAmmmmmBBBCAmCmDDmCmAmDmCmDmAmDmCmBAmDmmmDDAmCmDBAmCmDCmAmCmmmCmAmDmmmmmDCDmAmCDmAmCDmAmBCAmDmDmmDmmmmmmmCDmmmCDmmmCDmmmAAABCBmCmDDmCmBmDmCmDmBmDmCmABmDmmmDDBmCmDABmCmDCmBmCmmmCmBmDmmmmmDCDmBmCDmBmCDmBmACBmDmDmmDmmmmmmmBBBCCmDmmmmmmBCDmmmmBCDmmmmBCDmmmm"
noncomputable def fP8a : Tr × Tr := (tieT% scP 4 1 "CDBmmmCBmmm", tieT% scP 4 2 "BDmmm")
noncomputable def fP8b : Tr × Tr := (tieT% scP 4 3 "CDAmmmCAmmm", tieT% scP 4 4 "CDmmm")
noncomputable def fP8c : Tr × Tr := (tieT% scP 4 5 "DAmmABmmm", tieT% scP 4 6 "DAmmm")
noncomputable def fP8d : Tr × Tr := (tieT% scP 4 7 "CmBAmmm", tieT% scP 4 8 "CAmmm")
theorem rP8 : zP8.run scP [] aP8 [fP8a, fP8b, fP8c, fP8d] = true := by decide +kernel
theorem sP8 : zP8.trans qP8 = true := by decide +kernel

noncomputable def aP9 : Tr := tieT% scP 4 0 "ABCADDmBCmDmCAmmmmmBDmmCDmmADDmDmBCmDmCAmmmmmBDmmCDmmDDmDmDmABCmDmCmmCmAmDmCmmCmBAmBmCmDmmDmCAmmABDmmCDmmmBCDmmmDmCmAmmDDDACmmBCmmCCmDmmDACBmmmBCmmCDmCmAmmCDBmmmmCAmBmDCmmmmmmmDCCAmBmDmCADmmBDmmDmCDAmmAmBmDAmBmmAmBmDCAmmmCmmADmmBDmmDmDAmBmCmmmAmBmDmDAmBmDmCmmmAmBmDmDAmBmDmCAmmmmDAmBmDmCAmmmmmBBBCAmCmDDmCmAmDmCmDmAmDmCmBAmDmmmDDAmCmDBAmCmDCmAmCmmmCmAmDmmmmmDCDmAmCDmAmCDmAmBCAmDmDmmDmmmmmmmCDmmmCDmmmCDmmmAAABCBmCmDDmCmBmDmCmDmBmDmCmABmDmmmDDBmCmDABmCmDCmBmCmmmCmBmDmmmmmDCDmBmCDmBmCDmBmACBmDmDmmDmmmmmmmBBBCCmDmmmmmmBCDmmmmBCDmmmmBCDmmmm"
noncomputable def fP9a : Tr × Tr := (tieT% scP 4 1 "CDBmmmCBmmm", tieT% scP 4 2 "BDmmm")
noncomputable def fP9b : Tr × Tr := (tieT% scP 4 3 "CDAmmmCAmmm", tieT% scP 4 4 "CDmmm")
noncomputable def fP9c : Tr × Tr := (tieT% scP 4 5 "DAmmABmmm", tieT% scP 4 6 "DAmmm")
noncomputable def fP9d : Tr × Tr := (tieT% scP 4 7 "CmABmmm", tieT% scP 4 8 "CAmmm")
theorem rP9 : zP9.run scP [] aP9 [fP9a, fP9b, fP9c, fP9d] = true := by decide +kernel
theorem sP9 : zP9.trans qP9 = true := by decide +kernel

end AK
