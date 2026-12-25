import Cert.TP0

/-! # The search tree of box P, part 3, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aP20 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP20a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP20b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP20c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP20d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP20e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP20 : zP20.run scP [] aP20 [fP20a, fP20b, fP20c, fP20d, fP20e] = true := by decide +kernel
theorem sP20 : zP20.trans qP20 = true := by decide +kernel

noncomputable def aP21 : Tr := tieT% scP 6 0 "CDEABFDCmAmBmmECmAmBmmFCmAmBmmABCmDAmmCAmmmmCmBmDCmAmBmmECmAmBmmFCmAmBmmABCmDEmCmmCAmmmmCmBmDCmEmFmABmmBmmECmFmABmmBmmFCmABmmBmmABCmACmmBmCmDmmCmAmDmCmmCmBAmBmCmDmmCAmmABDmEmCmmDmEmFmCmmBDmEmFmCmmDmEmFmCmABmmmFFFDCmAmmECmAmmACmmCmBmDCmAmmECmAmmACmmCmBmDCmAmmECmAmmFACmmCmBmCmAmBmDmEmCmmAmCmBmCmmmmmCmBBAmDmEmCmBAmDmEmCmDmEmFFmFmFmBmmmmmmBCmAABmDmEmCmABmDmEmCmDmEmFFmFmFmAmmmmmmmEEEABFDCmAmmFCmAmmACmmCmBmDCmAmmFCmAmmACmmCmBmDCmAmmFCmAmmEACmmCmBmCmAmBmDmFmCmmAmCmBmCmmmmCmABmmmmmmDDDABEFECmAmmFCmAmmACmmCmBmECmAmmFCmAmmACmmCmBmECmAmmFCmAmmDACmmCmBmCmAmBmEmFmCmmAmCmBmCmmmmBCmAmBBCmAmEmmmmmAAACmBBmCmBmEmmmmmmmmmCCCADEFBADmmBADmmmDmEmFmCADmmBmDmEmFmDAFmmBmmAmBmEmFmDAEmmBmmAmBmEmFmCAmmmAmBmDmEmFmCAAmDmmBmDmDEmAmBmmmAmBmDmmBBAmDmEmFmBAmDmEmFmAmDmEmFmBCmmmmmmmmmAAABDBmDmEEmFFmBmDmEmFmBmDmEmFmACmmmmmmmmmmmmm"
noncomputable def fP21a : Tr × Tr := (tieT% scP 6 1 "CDBFEmmmmmm", tieT% scP 6 2 "m")
noncomputable def fP21b : Tr × Tr := (tieT% scP 6 3 "CDAFEmmmmmm", tieT% scP 6 4 "m")
noncomputable def fP21c : Tr × Tr := (tieT% scP 6 5 "ABDmEmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP21d : Tr × Tr := (tieT% scP 6 7 "CABmmmACBmmmm", tieT% scP 6 8 "m")
noncomputable def fP21e : Tr × Tr := (tieT% scP 6 9 "CABmmmACBmmmm", tieT% scP 6 10 "m")
noncomputable def fP21f : Tr × Tr := (tieT% scP 6 11 "CABmmmACBmmmm", tieT% scP 6 12 "m")
theorem rP21 : zP21.run scP [] aP21 [fP21a, fP21b, fP21c, fP21d, fP21e, fP21f] = true := by decide +kernel
theorem sP21 : zP21.trans qP21 = true := by decide +kernel

noncomputable def aP22 : Tr := tieT% scP 4 0 "ABCDBmAmCmDmBmAmCmDmBmAmCmDmBmAmCmmmDmmBBBCDmmmmmmAAABCDCmBmDmCmBmDmAmmmmmmmm"
noncomputable def fP22a : Tr × Tr := (tieT% scP 4 1 "CDmmBmm", tieT% scP 4 2 "m")
noncomputable def fP22b : Tr × Tr := (tieT% scP 4 3 "AmCmm", tieT% scP 4 4 "m")
noncomputable def fP22c : Tr × Tr := (tieT% scP 4 5 "ADmmDmm", tieT% scP 4 6 "m")
noncomputable def fP22d : Tr × Tr := (tieT% scP 4 7 "ACmmCmm", tieT% scP 4 8 "m")
theorem rP22 : zP22.run scP [] aP22 [fP22a, fP22b, fP22c, fP22d] = true := by decide +kernel
theorem sP22 : zP22.trans qP22 = true := by decide +kernel

noncomputable def aP23 : Tr := tieT% scP 5 0 "DABEBmDmEmBmDmAmEmBmDmAmCCmCmCmEmBmDmAmEmmCCCAmCEmBmDmAmEmmmmmmEBmDmEBmDmCmmmmBBBDmAAmDmmCEEmDmEmCmCmDmAmEmCmAmBmmECmECmDmAmDmECmAmBDmEmmmmmmCCCEEmDmEmAmDmAmBmmmmmmmmmAAABEBmDmCmmmBBBDmCEmmmmmmmmmDDDABCBmAAmBmmDECmEmBmCmEmAmBmCmAmEmBmAmCmEmBmmEEBmCmAmBmCmAmECmEBmAmCmBmmmmmmECmEmBmAmCmEmBmAmBCmAmCmmmmmmAAABBmCADEmmmmmmmmmmmm"
noncomputable def fP23a : Tr × Tr := (tieT% scP 5 1 "DBEmmmm", tieT% scP 5 2 "m")
noncomputable def fP23b : Tr × Tr := (tieT% scP 5 3 "Dmm", tieT% scP 5 4 "m")
noncomputable def fP23c : Tr × Tr := (tieT% scP 5 5 "BDmDmmBDmmm", tieT% scP 5 6 "m")
noncomputable def fP23d : Tr × Tr := (tieT% scP 5 7 "Bmm", tieT% scP 5 8 "m")
noncomputable def fP23e : Tr × Tr := (tieT% scP 5 9 "BDmDmmDCmmAmm", tieT% scP 5 10 "Bmm")
theorem rP23 : zP23.run scP [] aP23 [fP23a, fP23b, fP23c, fP23d, fP23e] = true := by decide +kernel
theorem sP23 : zP23.trans qP23 = true := by decide +kernel

noncomputable def aP24 : Tr := tieT% scP 6 0 "EFABCECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmEFmAmmABmmBmFmDFmmmmmmCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmBmEmEAmBmmmmmmCCmBBAmEmFmCmBAmEmFmCmEmFmBmmmmmmAAABCCmBmEmFmCmBmEmFmCmEmFmAmmmmmmmFFFACBDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmmmmEEEACBDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmmmm"
noncomputable def fP24a : Tr × Tr := (tieT% scP 6 1 "CEFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP24b : Tr × Tr := (tieT% scP 6 3 "CEFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP24c : Tr × Tr := (tieT% scP 6 5 "ABEmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP24d : Tr × Tr := (tieT% scP 6 7 "EABCEmAmmFCEmAmmmmmmEACBFmmmmmm", tieT% scP 6 8 "EFAmmmm")
noncomputable def fP24e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP24f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP24 : zP24.run scP [] aP24 [fP24a, fP24b, fP24c, fP24d, fP24e, fP24f] = true := by decide +kernel
theorem sP24 : zP24.trans qP24 = true := by decide +kernel

noncomputable def aP25 : Tr := tieT% scP 6 0 "ABCEFECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmFmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmEFmAmmABmmBmFmDEmmmmmmFFFDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmEEEDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmEFCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCFmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmBmEmEAmBmmmmmmmmBBBCFCmAmFmCmAmFmCmEEmEmEmFmBmmmmmmmmAAAFBCCmBmFmCmBmFmCmEEmEmEmFmAmmmmmmmmm"
noncomputable def fP25a : Tr × Tr := (tieT% scP 6 1 "CFEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP25b : Tr × Tr := (tieT% scP 6 3 "CFEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP25c : Tr × Tr := (tieT% scP 6 5 "ABEmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP25d : Tr × Tr := (tieT% scP 6 7 "ABCEEmAmmFmmEFCEmAmmmmmEmmEmm", tieT% scP 6 8 "Amm")
noncomputable def fP25e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP25f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP25 : zP25.run scP [] aP25 [fP25a, fP25b, fP25c, fP25d, fP25e, fP25f] = true := by decide +kernel
theorem sP25 : zP25.trans qP25 = true := by decide +kernel

noncomputable def aP26 : Tr := tieT% scP 6 0 "ABCEFECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmEFmAmmABmmBmFmDEmmmmmmFFFDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmEEEDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmEFCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDFmAmBmEmFmAmBmDEmCmmmmmmAmBmEmFmAmBmEmEAmBmmmmmmmmBBBCFCmAmFmCmAmFmCmEmmmmmmmAAAFBCCmBmFmCmBmFmCmEmmmmmmmm"
noncomputable def fP26a : Tr × Tr := (tieT% scP 6 1 "CFEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP26b : Tr × Tr := (tieT% scP 6 3 "CFEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP26c : Tr × Tr := (tieT% scP 6 5 "ABEmmmm", tieT% scP 6 6 "m")
noncomputable def fP26d : Tr × Tr := (tieT% scP 6 7 "ABCEEmAmmFmmEFCEmAmmmmmEmmEmm", tieT% scP 6 8 "Amm")
noncomputable def fP26e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP26f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP26 : zP26.run scP [] aP26 [fP26a, fP26b, fP26c, fP26d, fP26e, fP26f] = true := by decide +kernel
theorem sP26 : zP26.trans qP26 = true := by decide +kernel

noncomputable def aP27 : Tr := tieT% scP 5 0 "ABEmmmm"
noncomputable def fP27a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP27b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP27c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP27d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP27e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP27 : zP27.run scP [] aP27 [fP27a, fP27b, fP27c, fP27d, fP27e] = true := by decide +kernel
theorem sP27 : zP27.trans qP27 = true := by decide +kernel

noncomputable def aP28 : Tr := tieT% scP 5 0 "ABCAmAmECmEmCmEmBmCmEmBmDmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP28a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP28b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP28c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP28d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP28e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP28 : zP28.run scP [] aP28 [fP28a, fP28b, fP28c, fP28d, fP28e] = true := by decide +kernel
theorem sP28 : zP28.trans qP28 = true := by decide +kernel

noncomputable def aP29 : Tr := tieT% scP 5 0 "ABCAmAmECmEmCmEmBmCmEmBmDmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP29a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP29b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP29c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP29d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP29e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP29 : zP29.run scP [] aP29 [fP29a, fP29b, fP29c, fP29d, fP29e] = true := by decide +kernel
theorem sP29 : zP29.trans qP29 = true := by decide +kernel

noncomputable def aP30 : Tr := tieT% scP 5 0 "ADBmmmm"
noncomputable def fP30a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP30b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP30c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP30d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP30e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP30 : zP30.run scP [] aP30 [fP30a, fP30b, fP30c, fP30d, fP30e] = true := by decide +kernel
theorem sP30 : zP30.trans qP30 = true := by decide +kernel

noncomputable def aP31 : Tr := tieT% scP 5 0 "ABCAmAmDDmCmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP31a : Tr × Tr := (tieT% scP 5 1 "DCmmm", tieT% scP 5 2 "m")
noncomputable def fP31b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP31c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP31d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP31e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP31 : zP31.run scP [] aP31 [fP31a, fP31b, fP31c, fP31d, fP31e] = true := by decide +kernel
theorem sP31 : zP31.trans qP31 = true := by decide +kernel

noncomputable def aP32 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP32a : Tr × Tr := (tieT% scP 5 1 "DCmmm", tieT% scP 5 2 "m")
noncomputable def fP32b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP32c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP32d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP32e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP32 : zP32.run scP [] aP32 [fP32a, fP32b, fP32c, fP32d, fP32e] = true := by decide +kernel
theorem sP32 : zP32.trans qP32 = true := by decide +kernel

noncomputable def aP33 : Tr := tieT% scP 5 0 "ABCmmmm"
noncomputable def fP33a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP33b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP33c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP33d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP33e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP33 : zP33.run scP [] aP33 [fP33a, fP33b, fP33c, fP33d, fP33e] = true := by decide +kernel
theorem sP33 : zP33.trans qP33 = true := by decide +kernel

noncomputable def aP34 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmDmCmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP34a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP34b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP34c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP34d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP34e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP34 : zP34.run scP [] aP34 [fP34a, fP34b, fP34c, fP34d, fP34e] = true := by decide +kernel
theorem sP34 : zP34.trans qP34 = true := by decide +kernel

noncomputable def aP35 : Tr := tieT% scP 5 0 "ADBAmAmCCmDmCmDmBmCmDmBmEmmmCmmCDDAmCmDAmCmBmmmmmmm"
noncomputable def fP35a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP35b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP35c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP35d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP35e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP35 : zP35.run scP [] aP35 [fP35a, fP35b, fP35c, fP35d, fP35e] = true := by decide +kernel
theorem sP35 : zP35.trans qP35 = true := by decide +kernel

noncomputable def aP36 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP36a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP36b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP36c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP36 : zP36.run scP [] aP36 [fP36a, fP36b, fP36c] = true := by decide +kernel
theorem sP36 : zP36.trans qP36 = true := by decide +kernel

noncomputable def aP37 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmEBBAmEmBAmEmCmmmmmmm"
noncomputable def fP37a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP37b : Tr × Tr := (tieT% scP 5 3 "Emm", tieT% scP 5 4 "m")
noncomputable def fP37c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP37d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP37e : Tr × Tr := (tieT% scP 5 9 "ABmmm", tieT% scP 5 10 "m")
theorem rP37 : zP37.run scP [] aP37 [fP37a, fP37b, fP37c, fP37d, fP37e] = true := by decide +kernel
theorem sP37 : zP37.trans qP37 = true := by decide +kernel

noncomputable def aP38 : Tr := tieT% scP 3 0 "ABmmm"
noncomputable def fP38a : Tr × Tr := (tieT% scP 3 1 "Bmm", tieT% scP 3 2 "m")
noncomputable def fP38b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP38c : Tr × Tr := (tieT% scP 3 5 "ABmmm", tieT% scP 3 6 "m")
theorem rP38 : zP38.run scP [] aP38 [fP38a, fP38b, fP38c] = true := by decide +kernel
theorem sP38 : zP38.trans qP38 = true := by decide +kernel

noncomputable def aP39 : Tr := tieT% scP 6 0 "ABCDEFDCmAmBmmECmAmBmmFCmAmBmmABCmDAmmCAmmmmCmBmDCmAmBmmECmAmBmmFCmAmBmmABCmDEmCmmCAmmmmCmBmDCmFmEmABmmBmmECmFmABmmBmmFCmABmmBmmABCmACmmBmCmDmmCmAmDmCmmCmBAmBmCmDmmCAmmABDmEmCmmDmEmFmCmmBDmEmFmCmmDmEmFmCmBAmmmFFFDmEmACmmCmBmDmEmACmmCmBmDmEmFACmmCmBmCmAmBmDmEmCmmAmCmBmCmmmmmEEEFDmFmACmmCmBmDmFmACmmCmBmDmFmEACmmCmBmCmAmBmDmFmCmmAmCmBmCmmmmmmDDDEFEmFmACmmCmBmEmFmACmmCmBmEmFmDACmmCmBmCmAmBmEmFmCmmAmCmBmCmmmmmmmDEFCCCADmmBADmmmDmEmFmCADmmBmDmEmFmDAEmmBmmAmBmEmFmDAEmmBmmAmBmEmFmCAmmmAmBmDmEmFmCAAmDmmBmDmDEmAmBmmmmmmmmmmBBBCDCmAmDmCmAmDmCmEEmEmDmEmFmmmDDCmAmDCmAmEmmmmmDEFCCAmDmEmFmCAmDmEmFmAmDmEmFmBCmmmmmmmmmmmmAAABCDCmBmDmCmBmDmCmEEmEmDmEmFmmmDDCmBmDCmBmEmmmmmDEFCCBmDmEmFmCBmDmEmFmBmDmEmFmACmmmmmmmmmBBBCDmmmmmmmmm"
noncomputable def fP39a : Tr × Tr := (tieT% scP 6 1 "CDBEFmmmmmm", tieT% scP 6 2 "m")
noncomputable def fP39b : Tr × Tr := (tieT% scP 6 3 "CDAEFmmmmmm", tieT% scP 6 4 "m")
noncomputable def fP39c : Tr × Tr := (tieT% scP 6 5 "ABDmEmmmm", tieT% scP 6 6 "m")
noncomputable def fP39d : Tr × Tr := (tieT% scP 6 7 "CABmmmACBmmmm", tieT% scP 6 8 "m")
noncomputable def fP39e : Tr × Tr := (tieT% scP 6 9 "CABmmmACBmmmm", tieT% scP 6 10 "m")
noncomputable def fP39f : Tr × Tr := (tieT% scP 6 11 "CABmmmACBmmmm", tieT% scP 6 12 "m")
theorem rP39 : zP39.run scP [] aP39 [fP39a, fP39b, fP39c, fP39d, fP39e, fP39f] = true := by decide +kernel
theorem sP39 : zP39.trans qP39 = true := by decide +kernel

end AK
