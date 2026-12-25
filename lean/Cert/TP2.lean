import Cert.TP0

/-! # The search tree of box P, part 2, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aP10 : Tr := tieT% scP 6 0 "ABCDFDmFmAmCmBmDmFmAmCmBmDmFmEEmEmAmCmBmEmCmFmDmEmAmmmmmmmm"
noncomputable def fP10a : Tr × Tr := (tieT% scP 6 1 "CFmmm", tieT% scP 6 2 "m")
noncomputable def fP10b : Tr × Tr := (tieT% scP 6 3 "CFmmm", tieT% scP 6 4 "m")
noncomputable def fP10c : Tr × Tr := (tieT% scP 6 5 "Fmm", tieT% scP 6 6 "m")
noncomputable def fP10d : Tr × Tr := (tieT% scP 6 7 "Cmm", tieT% scP 6 8 "m")
noncomputable def fP10e : Tr × Tr := (tieT% scP 6 9 "AFmmm", tieT% scP 6 10 "m")
noncomputable def fP10f : Tr × Tr := (tieT% scP 6 11 "Cmm", tieT% scP 6 12 "m")
theorem rP10 : zP10.run scP [] aP10 [fP10a, fP10b, fP10c, fP10d, fP10e, fP10f] = true := by decide +kernel
theorem sP10 : zP10.trans qP10 = true := by decide +kernel

noncomputable def aP11 : Tr := tieT% scP 6 0 "ABCDFDCmAmmFCmAmmAEBCmFmCAmmmmmCmBmDCmAmmFCmAmmAEEmBCmDmCAmmmmmCmBmDCmFmAmBmmFCmAmBmmEEmEmABCmDmCmmCmAmEmDmCmmCmBAmEmBmCmDmmEmCAmmDFmABmmmFABmmmABCmmEmCAmmmBEmCBmmmEmCmDmmEEEAmCmBmCmDFmAmmABmmBmFmEDmmmmmmFFFEDmAmCmBmEmDmAmCmBmEmDmFACmmCmBmEmDmCmAmBmEmCmmmmmmmDDDEFFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmEmFmCmAmBmEmCmmmmmmmmDFCCCAmBmDmFmCAmBmDmFmEEmEmDAmBmmAmBmFmEmDAmBmmAmBmFmEmCFmmmEEEDmAmBmFmDmAmBmEFmCmmmmmmAmBmDmFmAmBmDmDAmBmmmmmmmmBBBCDCmAmDmCmAmDmCmFFmFmDmFmBmmmmmmmmAAABCDCmBmDmCmBmDmCmFFmFmDmFmAmmmmmmmmm"
noncomputable def fP11a : Tr × Tr := (tieT% scP 6 1 "CDFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP11b : Tr × Tr := (tieT% scP 6 3 "CDFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP11c : Tr × Tr := (tieT% scP 6 5 "ABDmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP11d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP11e : Tr × Tr := (tieT% scP 6 9 "ABCFFmAmmDmmDFCDmAmmmmmDmmDmm", tieT% scP 6 10 "DFAmmmm")
noncomputable def fP11f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP11 : zP11.run scP [] aP11 [fP11a, fP11b, fP11c, fP11d, fP11e, fP11f] = true := by decide +kernel
theorem sP11 : zP11.trans qP11 = true := by decide +kernel

noncomputable def aP12 : Tr := tieT% scP 6 0 "ABCDFDCmAmmFCmAmmAEBCmDmCAmmmmmCmBmDCmAmmFCmAmmAEEmBCmDmCAmmmmmCmBmDCmFmAmBmmFCmAmBmmEEmEmABCmDmCmmCmAmEmDmCmmCmBAmEmBmCmDmmEmCAmmDFmABmmmFABmmmABCmmEmCAmmmBEmCBmmmEmCmDmmEEEAmBmCmCmDFmAmmABmmBmFmEDmmmmmmFFFEDmAmCmBmEmDmAmCmBmEmDmFACmmCmBmEmDmCmAmBmEmCmmmmmmmDDDEFFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmEmFmCmAmBmEmCmmmmmmmmDFCCCAmBmDmFmCAmBmDmFmEEmEmDAmBmmAmBmFmEmDAmBmmAmBmFmEmCDmmmEEEDmAmBmFmDmAmBmEFmCmmmmmmAmBmDmFmAmBmDmDAmBmmmmmmmmBBBCDCmAmDmCmAmDmCmFFmFmDmFmBmmmmmmmmAAABCDCmBmDmCmBmDmCmFFmFmDmFmAmmmmmmmmm"
noncomputable def fP12a : Tr × Tr := (tieT% scP 6 1 "CDFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP12b : Tr × Tr := (tieT% scP 6 3 "CDFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP12c : Tr × Tr := (tieT% scP 6 5 "ABDmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP12d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP12e : Tr × Tr := (tieT% scP 6 9 "ABCDDmAmmFmmDFCDmAmmmmmDmmDmm", tieT% scP 6 10 "Amm")
noncomputable def fP12f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP12 : zP12.run scP [] aP12 [fP12a, fP12b, fP12c, fP12d, fP12e, fP12f] = true := by decide +kernel
theorem sP12 : zP12.trans qP12 = true := by decide +kernel

noncomputable def aP13 : Tr := tieT% scP 6 0 "ABCDFFCmAmmDCmAmmAEBCmDmCAmmmmmCmBmFCmAmmDCmAmmAEEmBCmFmCAmmmmmCmBmFCmDmAmBmmDCmAmBmmEEmEmABCmDmCmmCmAmEmDmCmmCmBAmEmBmCmDmmEmCAmmFDmABmmmDABmmmABCmmEmCAmmmBEmCBmmmEmCmDmmEEEAmBmCmCmFDmAmmABmmBmDmEDmmmmmmFFFEDmAmCmBmEmDmAmCmBmEmDmFACmmCmBmEmDmCmAmBmEmCmmmmmmmDDDEFFmAmCmBmEmFmAmCmBmEmFmDACmmCmBmEmFmCmAmBmEmCmmmmmmmmDFCCCAmBmDmFmCAmBmDmFmEEmEmFAmBmmAmBmDmEmFAmBmmAmBmDmEmCDmmmEEEFmAmBmDmFmAmBmEDmCmmmmmmAmBmDmFmAmBmDmDAmBmmmmmmmmBBBCDCmAmDmCmAmDmCmFmmmmmmmAAABCDCmBmDmCmBmDmCmFmmmmmmmm"
noncomputable def fP13a : Tr × Tr := (tieT% scP 6 1 "CDFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP13b : Tr × Tr := (tieT% scP 6 3 "CDFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP13c : Tr × Tr := (tieT% scP 6 5 "ABDmmmm", tieT% scP 6 6 "m")
noncomputable def fP13d : Tr × Tr := (tieT% scP 6 7 "CAmmACmmm", tieT% scP 6 8 "m")
noncomputable def fP13e : Tr × Tr := (tieT% scP 6 9 "ABCDDmAmmFmmDFCDmAmmmmmDmmDmm", tieT% scP 6 10 "Amm")
noncomputable def fP13f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP13 : zP13.run scP [] aP13 [fP13a, fP13b, fP13c, fP13d, fP13e, fP13f] = true := by decide +kernel
theorem sP13 : zP13.trans qP13 = true := by decide +kernel

noncomputable def aP14 : Tr := tieT% scP 3 0 "ABCmmmm"
noncomputable def fP14a : Tr × Tr := (tieT% scP 3 1 "Bmm", tieT% scP 3 2 "m")
noncomputable def fP14b : Tr × Tr := (tieT% scP 3 3 "Amm", tieT% scP 3 4 "m")
noncomputable def fP14c : Tr × Tr := (tieT% scP 3 5 "Amm", tieT% scP 3 6 "m")
theorem rP14 : zP14.run scP [] aP14 [fP14a, fP14b, fP14c] = true := by decide +kernel
theorem sP14 : zP14.trans qP14 = true := by decide +kernel

noncomputable def aP15 : Tr := tieT% scP 6 0 "EFABCECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmCmBmCmEFmAmmABmmBmFmDEmmmmmmCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmBmEmEAmBmmmmmmCCmBBAmEmFmCmBAmEmFmCmEmFmBmmmmmmAAABCCmBmFmEmCmBmEmFmCmEmFmAmmmmmmmFFFACBDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmmmmEEEACBDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmmmm"
noncomputable def fP15a : Tr × Tr := (tieT% scP 6 1 "CFEBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP15b : Tr × Tr := (tieT% scP 6 3 "CFEAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP15c : Tr × Tr := (tieT% scP 6 5 "ABEmmmABmmm", tieT% scP 6 6 "m")
noncomputable def fP15d : Tr × Tr := (tieT% scP 6 7 "EABCEmAmmFCEmAmmmmmmEACBFmmmmmm", tieT% scP 6 8 "EFAmmmm")
noncomputable def fP15e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP15f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP15 : zP15.run scP [] aP15 [fP15a, fP15b, fP15c, fP15d, fP15e, fP15f] = true := by decide +kernel
theorem sP15 : zP15.trans qP15 = true := by decide +kernel

noncomputable def aP16 : Tr := tieT% scP 6 0 "ABCEFECmAmmFCmAmmADBCmEmCAmmmmmCmBmECmAmmFCmAmmADDmBCmEmCAmmmmmCmBmECmFmAmBmmFCmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmEFmABmmmFABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmEFmAmmABmmBmFmDEmmmmmmFFFDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmEEEDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmEFCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmBmFmFAmBmmmmmmmmBBBCECmAmEmCmAmEmCmFFmFmEmFmBmmmmmmmmAAABCECmBmEmCmBmEmCmFFmFmEmFmAmmmmmmmmm"
noncomputable def fP16a : Tr × Tr := (tieT% scP 6 1 "CEFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP16b : Tr × Tr := (tieT% scP 6 3 "CEFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP16c : Tr × Tr := (tieT% scP 6 5 "BAEmmmBAmmm", tieT% scP 6 6 "m")
noncomputable def fP16d : Tr × Tr := (tieT% scP 6 7 "ABCEEmAmmFmmEFCEmAmmmmmEmmEmm", tieT% scP 6 8 "Amm")
noncomputable def fP16e : Tr × Tr := (tieT% scP 6 9 "CBmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP16f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP16 : zP16.run scP [] aP16 [fP16a, fP16b, fP16c, fP16d, fP16e, fP16f] = true := by decide +kernel
theorem sP16 : zP16.trans qP16 = true := by decide +kernel

noncomputable def aP17 : Tr := tieT% scP 6 0 "ABCEFFCmAmmECmAmmADBCmEmCAmmmmmCmBmFCmAmmECmAmmADDmBCmFmCAmmmmmCmBmFCmEmAmBmmECmAmBmmDDmDmABCmEmCmmCmAmDmEmCmmCmBAmDmBmCmEmmDmCAmmFEmABmmmEABmmmABCmmDmCAmmmBDmCBmmmDmCmEmmDDDAmBmCmCmFEmAmmABmmBmEmDEmmmmmmFFFDEmAmCmBmDmEmAmCmBmDmEmFACmmCmBmDmEmCmAmBmDmCmmmmmmmEEEDFFmAmCmBmDmFmAmCmBmDmFmEACmmCmBmDmFmCmAmBmDmCmmmmmmmmEFCCCAmBmEmFmCAmBmEmFmDDmDmEAmBmmAmBmFmDmEAmBmmAmBmFmDmCEmmmDDDEmAmBmFmEmAmBmDFmCmmmmmmAmBmEmFmAmBmEmEAmBmmmmmmmmBBBCFCmAmFmCmAmFmCmEmmmmmmmAAABCFCmBmFmCmBmFmCmEmmmmmmmm"
noncomputable def fP17a : Tr × Tr := (tieT% scP 6 1 "CEFBmmmmm", tieT% scP 6 2 "m")
noncomputable def fP17b : Tr × Tr := (tieT% scP 6 3 "CEFAmmmmm", tieT% scP 6 4 "m")
noncomputable def fP17c : Tr × Tr := (tieT% scP 6 5 "BAEmmmm", tieT% scP 6 6 "m")
noncomputable def fP17d : Tr × Tr := (tieT% scP 6 7 "ABCEEmAmmFmmEFCEmAmmmmmEmmEmm", tieT% scP 6 8 "Amm")
noncomputable def fP17e : Tr × Tr := (tieT% scP 6 9 "CAmmACmmm", tieT% scP 6 10 "m")
noncomputable def fP17f : Tr × Tr := (tieT% scP 6 11 "CAmmACmmm", tieT% scP 6 12 "m")
theorem rP17 : zP17.run scP [] aP17 [fP17a, fP17b, fP17c, fP17d, fP17e, fP17f] = true := by decide +kernel
theorem sP17 : zP17.trans qP17 = true := by decide +kernel

noncomputable def aP18 : Tr := tieT% scP 5 0 "ABEmmmm"
noncomputable def fP18a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP18b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP18c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP18d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP18e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP18 : zP18.run scP [] aP18 [fP18a, fP18b, fP18c, fP18d, fP18e] = true := by decide +kernel
theorem sP18 : zP18.trans qP18 = true := by decide +kernel

noncomputable def aP19 : Tr := tieT% scP 5 0 "AEBAmAmCCmEmEmCmBmCmEmBmDmmmCmmCDmmmm"
noncomputable def fP19a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP19b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP19c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP19d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP19e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP19 : zP19.run scP [] aP19 [fP19a, fP19b, fP19c, fP19d, fP19e] = true := by decide +kernel
theorem sP19 : zP19.trans qP19 = true := by decide +kernel

end AK
