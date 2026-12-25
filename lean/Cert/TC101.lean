import Cert.TC100

/-! # The search tree of box C10, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC100 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmEmEEEECmCCCCmmmmmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBEAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmDmmmAmmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC100a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC100b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC100c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC100d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC100e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC100 : qC100.run scC10 [] aC100 [fC100a, fC100b, fC100c, fC100d, fC100e] = true := by decide +kernel

noncomputable def aC101 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAEBCmABECmAAmEmmmmmmmmmmCDEmEDmACEBDmACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmDmmmAmmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC101a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC101b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC101c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC101d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC101e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC101 : qC101.run scC10 [] aC101 [fC101a, fC101b, fC101c, fC101d, fC101e] = true := by decide +kernel

noncomputable def aC102 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmmmmBCEmECmABECmAECmBAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmACEmBDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmDmmmAmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC102a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC102b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC102c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC102d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC102e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC102 : qC102.run scC10 [] aC102 [fC102a, fC102b, fC102c, fC102d, fC102e] = true := by decide +kernel

noncomputable def aC103 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmDmmmAmmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC103a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC103b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC103c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC103d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC103e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC103 : qC103.run scC10 [] aC103 [fC103a, fC103b, fC103c, fC103d, fC103e] = true := by decide +kernel

noncomputable def aC104 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmADmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADCEBADCEBDCAAmAmEmmmAmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC104a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC104b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC104c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC104d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC104e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC104 : qC104.run scC10 [] aC104 [fC104a, fC104b, fC104c, fC104d, fC104e] = true := by decide +kernel

noncomputable def aC105 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBDCmCDmABCDmABCDmAAmCmmmmmmmmmmDECmCEmACDEmBACEmDBCAAmmmmmmmmmmmmmECCmABDCmEABDCmEAAmDmmmmmmmmmmmCACDEBACEDBCDAAmAmEmmmAmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC105a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC105b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC105c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC105d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC105e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC105 : qC105.run scC10 [] aC105 [fC105a, fC105b, fC105c, fC105d, fC105e] = true := by decide +kernel

noncomputable def aC106 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmEmEABDCmEADCmBEAAmDmmmmmmmmmmmmmCDDmABCDmACDmBAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmEmmmAmmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC106a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC106b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC106c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC106d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC106e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC106 : qC106.run scC10 [] aC106 [fC106a, fC106b, fC106c, fC106d, fC106e] = true := by decide +kernel

noncomputable def aC107 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC107a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC107b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC107c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC107 : qC107.run scC10 [] aC107 [fC107a, fC107b, fC107c] = true := by decide +kernel

noncomputable def aC108 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCACBBAAmAmCAmmmACmmmAAmCAmmmACmAmmmBAmAmmmBCAmAmmmmBmACmAmBmmCmAmmmmBmCmABAmmmBmmmm"
noncomputable def fC108a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC108b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC108c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC108 : qC108.run scC10 [] aC108 [fC108a, fC108b, fC108c] = true := by decide +kernel

noncomputable def aC109 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmAEmDmmmmmmmmmmmEAECDBAECDBECAAmAmDmmABmmmAmmAmAmmmmmmAEDmmmmmmmmBmCmEmmmmmm"
noncomputable def fC109a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC109b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC109c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC109d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC109e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC109 : qC109.run scC10 [] aC109 [fC109a, fC109b, fC109c, fC109d, fC109e] = true := by decide +kernel

noncomputable def aC1010 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmADmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDCAAmAmEmmABmmmAmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1010a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1010b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1010c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1010d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1010e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1010 : qC1010.run scC10 [] aC1010 [fC1010a, fC1010b, fC1010c, fC1010d, fC1010e] = true := by decide +kernel

noncomputable def aC1011 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEACDEBACDEBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1011a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1011b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1011c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1011d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1011e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1011 : qC1011.run scC10 [] aC1011 [fC1011a, fC1011b, fC1011c, fC1011d, fC1011e] = true := by decide +kernel

noncomputable def aC1012 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEACDEBACDEBCDAAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1012a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1012b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1012c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1012d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1012e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1012 : qC1012.run scC10 [] aC1012 [fC1012a, fC1012b, fC1012c, fC1012d, fC1012e] = true := by decide +kernel

noncomputable def aC1013 : Tr := tieT% scC10 2 0 "Amm"
noncomputable def fC1013a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC1013b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC1013 : qC1013.run scC10 [] aC1013 [fC1013a, fC1013b] = true := by decide +kernel

noncomputable def aC1014 : Tr := tieT% scC10 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1014a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC1014b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC1014 : qC1014.run scC10 [] aC1014 [fC1014a, fC1014b] = true := by decide +kernel

noncomputable def aC1015 : Tr := tieT% scC10 3 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1015a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "m")
noncomputable def fC1015b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1015c : Tr × Tr := (tieT% scC10 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC10 3 6 "m")
theorem rC1015 : qC1015.run scC10 [qC1014] aC1015 [fC1015a, fC1015b, fC1015c] = true := by decide +kernel

noncomputable def aC1016 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1016a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC1016b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1016c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC1016 : qC1016.run scC10 [] aC1016 [fC1016a, fC1016b, fC1016c] = true := by decide +kernel

noncomputable def aC1017 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCEAAmAmDmmmAmmAmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1017a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1017b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1017c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1017d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1017e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1017 : qC1017.run scC10 [] aC1017 [fC1017a, fC1017b, fC1017c, fC1017d, fC1017e] = true := by decide +kernel

noncomputable def aC1018 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADECBADCEBDCAAmAmEmmmAmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1018a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1018b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1018c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1018d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1018e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1018 : qC1018.run scC10 [] aC1018 [fC1018a, fC1018b, fC1018c, fC1018d, fC1018e] = true := by decide +kernel

noncomputable def aC1019 : Tr := tieT% scC10 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1019a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC1019b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC1019 : qC1019.run scC10 [] aC1019 [fC1019a, fC1019b] = true := by decide +kernel

noncomputable def aC1020 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmCmmCmAmmmmBmCmABAmmmBmmmm"
noncomputable def fC1020a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "CmCmm")
noncomputable def fC1020b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1020c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC1020 : qC1020.run scC10 [] aC1020 [fC1020a, fC1020b, fC1020c] = true := by decide +kernel

noncomputable def aC1021 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmBmmCmAmmmmBmCmABAmmmBmmmm"
noncomputable def fC1021a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC1021b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1021c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC1021 : qC1021.run scC10 [] aC1021 [fC1021a, fC1021b, fC1021c] = true := by decide +kernel

noncomputable def aC1022 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmmmmBCEmECmABECmAECmBAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmDmmmAmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC1022a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1022b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1022c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1022d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1022e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1022 : qC1022.run scC10 [] aC1022 [fC1022a, fC1022b, fC1022c, fC1022d, fC1022e] = true := by decide +kernel

noncomputable def aC1023 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1023a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1023 : qC1023.run scC10 [] aC1023 [fC1023a] = true := by decide +kernel

noncomputable def aC1024 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1024a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1024 : qC1024.run scC10 [] aC1024 [fC1024a] = true := by decide +kernel

noncomputable def aC1025 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1025a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1025 : qC1025.run scC10 [] aC1025 [fC1025a] = true := by decide +kernel

noncomputable def aC1026 : Tr := tieT% scC10 1 0 "AmAAsAAmAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC1026a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1026 : qC1026.run scC10 [qC1023, qC1024, qC1025] aC1026 [fC1026a] = true := by decide +kernel

noncomputable def aC1027 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1027a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1027 : qC1027.run scC10 [] aC1027 [fC1027a] = true := by decide +kernel

noncomputable def aC1028 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1028a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1028 : qC1028.run scC10 [] aC1028 [fC1028a] = true := by decide +kernel

noncomputable def aC1029 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1029a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1029 : qC1029.run scC10 [] aC1029 [fC1029a] = true := by decide +kernel

noncomputable def aC1030 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1030a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1030 : qC1030.run scC10 [] aC1030 [fC1030a] = true := by decide +kernel

noncomputable def aC1031 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1031a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1031 : qC1031.run scC10 [] aC1031 [fC1031a] = true := by decide +kernel

noncomputable def aC1032 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1032a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1032 : qC1032.run scC10 [] aC1032 [fC1032a] = true := by decide +kernel

noncomputable def aC1033 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1033a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1033 : qC1033.run scC10 [] aC1033 [fC1033a] = true := by decide +kernel

noncomputable def aC1034 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1034a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1034 : qC1034.run scC10 [] aC1034 [fC1034a] = true := by decide +kernel

noncomputable def aC1035 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1035a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1035 : qC1035.run scC10 [] aC1035 [fC1035a] = true := by decide +kernel

noncomputable def aC1036 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1036a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1036 : qC1036.run scC10 [] aC1036 [fC1036a] = true := by decide +kernel

noncomputable def aC1037 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1037a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1037 : qC1037.run scC10 [] aC1037 [fC1037a] = true := by decide +kernel

noncomputable def aC1038 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1038a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1038 : qC1038.run scC10 [] aC1038 [fC1038a] = true := by decide +kernel

noncomputable def aC1039 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1039a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1039 : qC1039.run scC10 [] aC1039 [fC1039a] = true := by decide +kernel

noncomputable def aC1040 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1040a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1040 : qC1040.run scC10 [] aC1040 [fC1040a] = true := by decide +kernel

noncomputable def aC1041 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1041a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1041 : qC1041.run scC10 [] aC1041 [fC1041a] = true := by decide +kernel

noncomputable def aC1042 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1042a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1042 : qC1042.run scC10 [] aC1042 [fC1042a] = true := by decide +kernel

noncomputable def aC1043 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1043a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1043 : qC1043.run scC10 [] aC1043 [fC1043a] = true := by decide +kernel

noncomputable def aC1044 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1044a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1044 : qC1044.run scC10 [] aC1044 [fC1044a] = true := by decide +kernel

noncomputable def aC1045 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1045a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1045 : qC1045.run scC10 [] aC1045 [fC1045a] = true := by decide +kernel

noncomputable def aC1046 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1046a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1046 : qC1046.run scC10 [] aC1046 [fC1046a] = true := by decide +kernel

noncomputable def aC1047 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1047a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1047 : qC1047.run scC10 [] aC1047 [fC1047a] = true := by decide +kernel

noncomputable def aC1048 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1048a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1048 : qC1048.run scC10 [] aC1048 [fC1048a] = true := by decide +kernel

noncomputable def aC1049 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1049a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1049 : qC1049.run scC10 [] aC1049 [fC1049a] = true := by decide +kernel

noncomputable def aC1050 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1050a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1050 : qC1050.run scC10 [] aC1050 [fC1050a] = true := by decide +kernel

noncomputable def aC1051 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1051a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1051 : qC1051.run scC10 [] aC1051 [fC1051a] = true := by decide +kernel

noncomputable def aC1052 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1052a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1052 : qC1052.run scC10 [] aC1052 [fC1052a] = true := by decide +kernel

noncomputable def aC1053 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1053a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1053 : qC1053.run scC10 [] aC1053 [fC1053a] = true := by decide +kernel

noncomputable def aC1054 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1054a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1054 : qC1054.run scC10 [] aC1054 [fC1054a] = true := by decide +kernel

noncomputable def aC1055 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1055a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1055 : qC1055.run scC10 [] aC1055 [fC1055a] = true := by decide +kernel

noncomputable def aC1056 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1056a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1056 : qC1056.run scC10 [] aC1056 [fC1056a] = true := by decide +kernel

noncomputable def aC1057 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1057a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1057 : qC1057.run scC10 [] aC1057 [fC1057a] = true := by decide +kernel

noncomputable def aC1058 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1058a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1058 : qC1058.run scC10 [] aC1058 [fC1058a] = true := by decide +kernel

noncomputable def aC1059 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1059a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1059 : qC1059.run scC10 [] aC1059 [fC1059a] = true := by decide +kernel

noncomputable def aC1060 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1060a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1060 : qC1060.run scC10 [] aC1060 [fC1060a] = true := by decide +kernel

noncomputable def aC1061 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1061a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1061 : qC1061.run scC10 [] aC1061 [fC1061a] = true := by decide +kernel

noncomputable def aC1062 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1062a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1062 : qC1062.run scC10 [] aC1062 [fC1062a] = true := by decide +kernel

noncomputable def aC1063 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1063a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1063 : qC1063.run scC10 [] aC1063 [fC1063a] = true := by decide +kernel

noncomputable def aC1064 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1064a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1064 : qC1064.run scC10 [] aC1064 [fC1064a] = true := by decide +kernel

noncomputable def aC1065 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1065a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1065 : qC1065.run scC10 [] aC1065 [fC1065a] = true := by decide +kernel

noncomputable def aC1066 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1066a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1066 : qC1066.run scC10 [] aC1066 [fC1066a] = true := by decide +kernel

noncomputable def aC1067 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1067a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1067 : qC1067.run scC10 [] aC1067 [fC1067a] = true := by decide +kernel

noncomputable def aC1068 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1068a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1068 : qC1068.run scC10 [] aC1068 [fC1068a] = true := by decide +kernel

noncomputable def aC1069 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1069a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1069 : qC1069.run scC10 [] aC1069 [fC1069a] = true := by decide +kernel

noncomputable def aC1070 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1070a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1070 : qC1070.run scC10 [] aC1070 [fC1070a] = true := by decide +kernel

noncomputable def aC1071 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1071a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1071 : qC1071.run scC10 [] aC1071 [fC1071a] = true := by decide +kernel

noncomputable def aC1072 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1072a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1072 : qC1072.run scC10 [] aC1072 [fC1072a] = true := by decide +kernel

noncomputable def aC1073 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1073a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1073 : qC1073.run scC10 [] aC1073 [fC1073a] = true := by decide +kernel

noncomputable def aC1074 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1074a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1074 : qC1074.run scC10 [] aC1074 [fC1074a] = true := by decide +kernel

noncomputable def aC1075 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1075a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1075 : qC1075.run scC10 [] aC1075 [fC1075a] = true := by decide +kernel

noncomputable def aC1076 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1076a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1076 : qC1076.run scC10 [] aC1076 [fC1076a] = true := by decide +kernel

noncomputable def aC1077 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1077a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1077 : qC1077.run scC10 [] aC1077 [fC1077a] = true := by decide +kernel

noncomputable def aC1078 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1078a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1078 : qC1078.run scC10 [] aC1078 [fC1078a] = true := by decide +kernel

noncomputable def aC1079 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1079a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1079 : qC1079.run scC10 [] aC1079 [fC1079a] = true := by decide +kernel

noncomputable def aC1080 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1080a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1080 : qC1080.run scC10 [] aC1080 [fC1080a] = true := by decide +kernel

noncomputable def aC1081 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1081a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1081 : qC1081.run scC10 [] aC1081 [fC1081a] = true := by decide +kernel

noncomputable def aC1082 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1082a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1082 : qC1082.run scC10 [] aC1082 [fC1082a] = true := by decide +kernel

noncomputable def aC1083 : Tr := tieT% scC10 1 0 "Amm"
noncomputable def fC1083a : Tr × Tr := (tieT% scC10 1 1 "m", tieT% scC10 1 2 "m")
theorem rC1083 : qC1083.run scC10 [] aC1083 [fC1083a] = true := by decide +kernel

noncomputable def aC1084 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC1084a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "m")
noncomputable def fC1084b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1084c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1084d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1084e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1084 : qC1084.run scC10 [] aC1084 [fC1084a, fC1084b, fC1084c, fC1084d, fC1084e] = true := by decide +kernel

noncomputable def aC1085 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEAECDBAECDBECAAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1085a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1085b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1085c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1085d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1085e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1085 : qC1085.run scC10 [] aC1085 [fC1085a, fC1085b, fC1085c, fC1085d, fC1085e] = true := by decide +kernel

noncomputable def aC1086 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEAECDBAECDBECAAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1086a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1086b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1086c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1086d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1086e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1086 : qC1086.run scC10 [] aC1086 [fC1086a, fC1086b, fC1086c, fC1086d, fC1086e] = true := by decide +kernel

noncomputable def aC1087 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC1087a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "m")
noncomputable def fC1087b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1087c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1087d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1087e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1087 : qC1087.run scC10 [] aC1087 [fC1087a, fC1087b, fC1087c, fC1087d, fC1087e] = true := by decide +kernel

noncomputable def aC1088 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDBEmACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1088a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1088b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1088c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1088d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1088e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1088 : qC1088.run scC10 [] aC1088 [fC1088a, fC1088b, fC1088c, fC1088d, fC1088e] = true := by decide +kernel

noncomputable def aC1089 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1089a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1089b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1089c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1089d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1089e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1089 : qC1089.run scC10 [] aC1089 [fC1089a, fC1089b, fC1089c, fC1089d, fC1089e] = true := by decide +kernel

noncomputable def aC1090 : Tr := tieT% scC10 5 0 "AmEmEBAEAEBmBmBmAAmmmmmmmBCCmDmDABDCmEABDCmEAAmmmmmmmmmmmmCDDmAECDmBACDmEBCAAmmmmmmmmmmmmDACEDBACDEBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1090a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1090b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1090c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1090d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1090e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1090 : qC1090.run scC10 [] aC1090 [fC1090a, fC1090b, fC1090c, fC1090d, fC1090e] = true := by decide +kernel

noncomputable def aC1091 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1091a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1091b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1091c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1091d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1091e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1091 : qC1091.run scC10 [] aC1091 [fC1091a, fC1091b, fC1091c, fC1091d, fC1091e] = true := by decide +kernel

noncomputable def aC1092 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmCmmmm"
noncomputable def fC1092a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC1092b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1092c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC1092 : qC1092.run scC10 [] aC1092 [fC1092a, fC1092b, fC1092c] = true := by decide +kernel

noncomputable def aC1093 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1093a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC1093b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1093c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC1093 : qC1093.run scC10 [] aC1093 [fC1093a, fC1093b, fC1093c] = true := by decide +kernel

noncomputable def aC1094 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABECmDAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACEDBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1094a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1094b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1094c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1094d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1094e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1094 : qC1094.run scC10 [] aC1094 [fC1094a, fC1094b, fC1094c, fC1094d, fC1094e] = true := by decide +kernel

noncomputable def aC1095 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmADCBEmACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1095a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1095b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1095c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1095d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1095e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1095 : qC1095.run scC10 [] aC1095 [fC1095a, fC1095b, fC1095c, fC1095d, fC1095e] = true := by decide +kernel

noncomputable def aC1096 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEADECBADCEBDCAAmAmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1096a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1096b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1096c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1096d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1096e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1096 : qC1096.run scC10 [] aC1096 [fC1096a, fC1096b, fC1096c, fC1096d, fC1096e] = true := by decide +kernel

noncomputable def aC1097 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmmmmmmmADmmmmmmmEmDmmmmmm"
noncomputable def fC1097a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC1097b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC1097c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC1097d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC1097e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC1097 : qC1097.run scC10 [] aC1097 [fC1097a, fC1097b, fC1097c, fC1097d, fC1097e] = true := by decide +kernel

noncomputable def aC1098 : Tr := tieT% scC10 2 0 "AmBAABmBmBmAAmAmmmmmBABABBAAmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmBAAmmmAmmm"
noncomputable def fC1098a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "BmBmm")
noncomputable def fC1098b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC1098 : qC1098.run scC10 [] aC1098 [fC1098a, fC1098b] = true := by decide +kernel

noncomputable def aC1099 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBABABBAAmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmBAAmmmAmmm"
noncomputable def fC1099a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC1099b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC1099c : Tr × Tr := (tieT% scC10 3 5 "AmBAABmBmBmABmAq0;tmABmtAmmmmmmmBABABABAq0;BAtABttmtmABmmmBtmAmmmttmmmtmBtmBmmmAmttAmBBmmmmmtmBAttmBmmtAmmmmmttAAtmBmBmtmAmmBmmBmAmmABmABmtABmmmmmmAAmtBmmmBmmAtmmtBAtmBAtmAmBmmBmtmAmmmmmABtAmtBmmmmmBBmABmtmmmtmBAmBmmmBAtmABtmABmmmmmmAAtmBmBmtmAmmBmmBmAmmAmBAmmmBmABAmmmBmAmmmBmABAmmmBmAmmm", tieT% scC10 3 6 "m")
theorem rC1099 : qC1099.run scC10 [qC1098] aC1099 [fC1099a, fC1099b, fC1099c] = true := by decide +kernel

noncomputable def aC10100 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC10100a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC10100b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC10100c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC10100 : qC10100.run scC10 [] aC10100 [fC10100a, fC10100b, fC10100c] = true := by decide +kernel

noncomputable def aC10101 : Tr := tieT% scC10 5 0 "AmBmBCmCEmEDDmACEDmBACEDmBCAAmmmmmmmmmmmmDAECDBAECDBECAAmAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC10101a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10101b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10101c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10101d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10101e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10101 : qC10101.run scC10 [] aC10101 [fC10101a, fC10101b, fC10101c, fC10101d, fC10101e] = true := by decide +kernel

noncomputable def aC10102 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCEmECmABECmABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmmmmmmmmmmmEAECDBAECDBECAAmAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC10102a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10102b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10102c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10102d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10102e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10102 : qC10102.run scC10 [] aC10102 [fC10102a, fC10102b, fC10102c, fC10102d, fC10102e] = true := by decide +kernel

noncomputable def aC10103 : Tr := tieT% scC10 2 0 "Amm"
noncomputable def fC10103a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC10103b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC10103 : qC10103.run scC10 [] aC10103 [fC10103a, fC10103b] = true := by decide +kernel

noncomputable def aC10104 : Tr := tieT% scC10 2 0 "Amm"
noncomputable def fC10104a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC10104b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC10104 : qC10104.run scC10 [] aC10104 [fC10104a, fC10104b] = true := by decide +kernel

noncomputable def aC10105 : Tr := tieT% scC10 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC10105a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC10105b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC10105 : qC10105.run scC10 [] aC10105 [fC10105a, fC10105b] = true := by decide +kernel

noncomputable def aC10106 : Tr := tieT% scC10 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC10106a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "m")
noncomputable def fC10106b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC10106 : qC10106.run scC10 [] aC10106 [fC10106a, fC10106b] = true := by decide +kernel

noncomputable def aC10107 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABECmDAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACEDBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC10107a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10107b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10107c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10107d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10107e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10107 : qC10107.run scC10 [] aC10107 [fC10107a, fC10107b, fC10107c, fC10107d, fC10107e] = true := by decide +kernel

noncomputable def aC10108 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC10108a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10108b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10108c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10108d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10108e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10108 : qC10108.run scC10 [] aC10108 [fC10108a, fC10108b, fC10108c, fC10108d, fC10108e] = true := by decide +kernel

noncomputable def aC10109 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEADECBADCEBDCAAmAmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC10109a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10109b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10109c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10109d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10109e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10109 : qC10109.run scC10 [] aC10109 [fC10109a, fC10109b, fC10109c, fC10109d, fC10109e] = true := by decide +kernel

noncomputable def aC10110 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC10110a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10110b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10110c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10110d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10110e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10110 : qC10110.run scC10 [] aC10110 [fC10110a, fC10110b, fC10110c, fC10110d, fC10110e] = true := by decide +kernel

noncomputable def aC10111 : Tr := tieT% scC10 2 0 "AmBAABmBmBmAAmAmmmmmBABABBAAmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmBAAmmmAmmm"
noncomputable def fC10111a : Tr × Tr := (tieT% scC10 2 1 "m", tieT% scC10 2 2 "BmBmm")
noncomputable def fC10111b : Tr × Tr := (tieT% scC10 2 3 "m", tieT% scC10 2 4 "m")
theorem rC10111 : qC10111.run scC10 [] aC10111 [fC10111a, fC10111b] = true := by decide +kernel

noncomputable def aC10112 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBABABBAAmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmBAAmmmAmmm"
noncomputable def fC10112a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC10112b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC10112c : Tr × Tr := (tieT% scC10 3 5 "AmBAABmBmBmABmAq0;tmABmtAmmmmmmmBABABABAq0;BAtABttmtmABmmmBtmAmmmttmmmtmBtmBmmmAmttAmBBmmmmmtmBAttmBmmtAmmmmmttAAtmBmBmtmAmmBmmBmAmmABmABmtABmmmmmmAAmtBmmmBmmAtmmtBAtmBAtmAmBmmBmtmAmmmmmABtAmtBmmmmmBBmABmtmmmtmBAmBmmmBAtmABtmABmmmmmmAAtmBmBmtmAmmBmmBmAmmAmBAmmmBmABAmmmBmAmmmBmABAmmmBmAmmm", tieT% scC10 3 6 "m")
theorem rC10112 : qC10112.run scC10 [qC10111] aC10112 [fC10112a, fC10112b, fC10112c] = true := by decide +kernel

noncomputable def aC10113 : Tr := tieT% scC10 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC10113a : Tr × Tr := (tieT% scC10 3 1 "m", tieT% scC10 3 2 "BmBmm")
noncomputable def fC10113b : Tr × Tr := (tieT% scC10 3 3 "m", tieT% scC10 3 4 "m")
noncomputable def fC10113c : Tr × Tr := (tieT% scC10 3 5 "m", tieT% scC10 3 6 "m")
theorem rC10113 : qC10113.run scC10 [] aC10113 [fC10113a, fC10113b, fC10113c] = true := by decide +kernel

noncomputable def aC10114 : Tr := tieT% scC10 5 0 "AmBmBCmCEmEDDmAECDmBACEDmBCAAmmmmmmmmmmmmDAEDCBAECDBECAAmAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC10114a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10114b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10114c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10114d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10114e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10114 : qC10114.run scC10 [] aC10114 [fC10114a, fC10114b, fC10114c, fC10114d, fC10114e] = true := by decide +kernel

noncomputable def aC10115 : Tr := tieT% scC10 5 0 "AmBAABmBmBmAAmmmmmBCEmECmABECmABECmAAmmmmmmmmmmCDEmEDmAECDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmmmmmmmmmmmEAECDBAECDBECAAmAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC10115a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10115b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10115c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10115d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10115e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10115 : qC10115.run scC10 [] aC10115 [fC10115a, fC10115b, fC10115c, fC10115d, fC10115e] = true := by decide +kernel

noncomputable def aC10116 : Tr := tieT% scC10 5 0 "AmBmBEmEABEABEBAAmEmmmmmmBmBmmmmBmEmAmmmm"
noncomputable def fC10116a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10116b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10116c : Tr × Tr := (tieT% scC10 5 5 "Amm", tieT% scC10 5 6 "m")
noncomputable def fC10116d : Tr × Tr := (tieT% scC10 5 7 "Amm", tieT% scC10 5 8 "m")
noncomputable def fC10116e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10116 : qC10116.run scC10 [] aC10116 [fC10116a, fC10116b, fC10116c, fC10116d, fC10116e] = true := by decide +kernel

noncomputable def aC10117 : Tr := tieT% scC10 5 0 "AmBmBCmCDmDEmEAECDBAECDBECAAmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC10117a : Tr × Tr := (tieT% scC10 5 1 "m", tieT% scC10 5 2 "BmBmm")
noncomputable def fC10117b : Tr × Tr := (tieT% scC10 5 3 "m", tieT% scC10 5 4 "m")
noncomputable def fC10117c : Tr × Tr := (tieT% scC10 5 5 "m", tieT% scC10 5 6 "m")
noncomputable def fC10117d : Tr × Tr := (tieT% scC10 5 7 "m", tieT% scC10 5 8 "m")
noncomputable def fC10117e : Tr × Tr := (tieT% scC10 5 9 "m", tieT% scC10 5 10 "m")
theorem rC10117 : qC10117.run scC10 [] aC10117 [fC10117a, fC10117b, fC10117c, fC10117d, fC10117e] = true := by decide +kernel

noncomputable def tC100 : Tr := srch% scC10 nC100 "tstttttt13mm0t3mm2mmtt3m2m1m0mm3m02m1mmm3m2m1mm13m2mm03mm3m2m0mm13m2mm0m3m2mm0123mmmmm1m0mm1tmm0m3mmt13m21mmtmm0tm13mmm3mm13t01mmm1m03mmm212m3mm0tm2mmmt1m0mm1m0mtm013mmmm0t023mmm3mm033mm2mm3m2mm03m2m1mmmttmt13mm0mm0131m0mm2mm3m0mmtmmt1t3tmm2tmmtmm230mmmtm1mm0t2mm03mm3mmtm3mm1t313mm03mmm201tm3mmmm1m0mm3131mm2tmtmmm03m2mmm211m3mm0t3mmtttttt3mmmmmmmm23mm3mm1t3mmtmm01mmm03t0mm0tmtmmm2tm0mm10mmtm0mmttm3mm3tmm2m1mmtttm0tm2mmmt0t02m1mtmtt0mmmm22tmttmmmmm02tmm1mm2mmt2tm2mmmm020tmmm0tmm1mm2mmtt02t02mmmm10mm0mtmm2m1m0mtmm020mtmm10mm0tmmm2m1mm0t02tmm11mmtm1mm22mtmm120mmmm12t0tmmtt2mmmm0mmt0t1mmmt2mmm0mmt0ttmmmtmm0mmt122mmmmtt2m1mm2mm2m1mmstt1t3tm1m0mm213mm0mm1m0mm3t1m0t3mmmm1m0m2tmtmmm21tt2mmmm0ttmmmtmtmt3mmmt1m0m013mmmm1m0mt3m2m1mmt3m21mm0mmm0tt03mm3mm03mm3mm03t0mmmtt2mmmmt3m2mm3tmtmm2m1mmt3m1mmt3m2m1mm3m2tmm13mmm1t3t13mm0mtmm1m03mm3mm213mm0tmmm1tm3mm0tmmtm3mm31t3mmm0t3mmmt3mm3mm21t3mmm0t3mmmtmm1t3mmm0t3mmmtmm0t030mm2mm3tmm2mm0t3m2mm3mm3tmm2m1mm3tttm2mmtt3m2m1mm0mmmm2tt0t2mmm3mmtt2m1m0m3mmmmtmm1tt1m3m2mmtt3m2m1mmmm1mm0t0m3mtmmtmmttmt3m1mm33mm2m1mmt0tttttt3mmmmmmmmmmt1t231tmm03mm3tmmm12mm02mmtmm01mmt23mmmm31t3mmt2mmm03mtmm2tmmm2123mm3mm023mm3mmtmm13mtmm0tm3mmtmm0t030mm2mm3m12mmm033mm2m1mm23mm1mmt23mtmm1mt0mmm03m2m1mmm13t013tmm2mm3mm3tm1mm2tmmm1t3mm3mm031mm2mmt31m0mm21mmm3m20mmm2t13m2mm032mmmt3mm2mm123mm3mm02m3mmt3m2mm3mmt1t3mm3mm0tm3mmt3m2mm3m2mmt013mmm23m1mmtmm1m0m3m2mm003t0mm2mmt2mm2m1mmt13tm3mm2mtmmm3tt0mmm0mm2tmm1t0mmmm3tmt3mm3m2mmt022mm11mmmm23tm1mm2mm11m3mm00mmmtttt0131m0mm21mm1mm03mmmt0mmm1313mm03mmm212mmm1m0mm003m2mm3mm3mm0131tt3mmmm0ttmmmtm3m2m1mm21tt1mmmm0tt2mmmmt23mmm230mm1mm31mmm0tt1mmmmtm23mmm0tt3m2m1mmm3mmt3m122mmmm3m23m0mm11m0mmm0t3m1mm3m20mm13mm0mmm1t3t01mmm1m0mm2t1m0mm1m0mm1mt0mmm231t3mm3mm0t3mmmt2mm3mm0t13mm2mm1mmtm2mm01tmmmtmm0tt3tmm2m1mm30mm12mmm30t3mmmtm3mm20mtmm10mm0mmt3t1mmtt3mmmm02tt2m3mm2m1mmtt2m0mmmm1t3tm1mm0mmtt30mm1m2mmmmt0tmm2mmtt3m2m1mmmmttm3mm03m2tmm1mtmmmt03m2mm3ttmmm0tttttt2m1mmmmmmmmtmt0mmt0mmmt13mm0m3mm3m2m1mmt1t31t3mm3mm0tmmt3m2mmt3m2mmm21t3mmm0tm2mmt32mm2mm321mmm2mm01tmmmt3mmtt3mmmm3013m2mm3m2mm3mtmm201tmt23mmmm21mmmt2mm23mmm01m2mmtmm0t30tmmtm3mm20mtmtmm10mtmm0mm30mtmm20tmmtmm01mm1tmmmt3t0mm3m2mm12tmmtm1mm0mm3t3m1mmt3m2mmm2t2m1mmt30mmmm11tmmtmtmm0t3mmt0mmm0mm131t3mm3mmt0m3m2mmt0mt3mmm03mmm2t1m0m2t3mm3mm3mmtt1m0m23mmm1m0mm1m0mmt13mm0mtm3mmt1mt0m3mmm1m0mm00t3m2mm3m12mmmt3tmm2tm2mm1mmt3tmm2t2mmm1mt0mmm3m1mmt032mm2tm2mm1tmmm3m2m1mm3t0mm0mm22mt1mm03mmm1t3mm0mm0t0mm3m2mmt3mm3m2mmtt020t2mmt2mmmt20mm1mmt20m0mm1mmm1t02mmm0t1mmmtmmt02mm2mm0tmmtmm2ttmmtmm1tmmtmtmm020t2mm2mmt2mm2m1mm10t1mm21mmmtmmt0mm0mmt2m1mm22mm1mm0t20t2mm2mmt2mm2mm10tmmtmm0tm2mmtmm120ttmm2mmttmmmt0mm0mmt0tmmm0mmt2m1mm2tmm1m0mm"
theorem cC100 : scC10.run [] [] tC100 nC100 = true := by decide +kernel

noncomputable def tC101 : Tr := srch% scC10 nC101 "30mt0t33m1m0m3m1m0msmmm2m131m0m31m0msmmm2m1m0msmmm2m1m0m3mm30m30msmmm0m2smmm1smmmsmmm20m32m10msmmm0msmmm2m1m0msmmm10m310msmmm0msmmm21m0msmmm10msmmm0msmmm0m30msmmm20msmmm10msmmmmm33t03m2m1m0smmmmm03m2m1mm30smmmm2m10smmmm0smmmsmmm2tm0m32m1m0smmmm2mm10t1m30smmmmm3mmtm31m0smmmsmmm2m1m0smmmm0t30smmmsmmm20smmmm10smmmsmmm0smmmsmmm30msmmm2m10msmmm0smmmsmmmt3m2m1m0smmmm30smmmsmmm20smmmsmmm10smmmsmmm0smmmsmmm2320mtmm10mmt031m0smmmsmmmmm02m31m0msmmmm32m10smmmm0smmmsmmm2m1m0smmmm1m0mm1t3103mmm0310smmmm0smmmsmmm21m0smmmm10smmmm0smmmsmmm1m30smmmmm1m2032m1m0smmmmmm031m0smmmsmmm2m1m0smmmm3mm310m1m30smmmmm0310msmmm0smmmsmmm1m0m2smmmsmmm310smmmsmmm0smmmsmmm210smmmm0smmmsmmm10smmmsmmm0smmmsmmm21m0m31m20smmmm0smmmsmmmm10mm031m0msmmm2m1m0msmmm310smmmm0smmmsmmm1m20smmmm0smmmsmmmsmmmt30m0m303m2m1mm3smmm2smmm1smmmsmmm2320smmmm10msmmm0msmmm1m0msmmm131m0msmmm2m1m0msmmm30smmmsmmm20msmmm10smmmsmmm0smmmsmmm20m3120mm0m321mmm2m1mm0m32m10msmmm0smmmsmmm2m1m0msmmm2m10mm0m32mm2m1mm10m310m1m0m3smmmm0m310smmmsmmm0smmmsmmm210msmmm0smmmsmmm10msmmm0smmmsmmm120m3mmm0m231m0m2smmmsmmmm310msmmm0smmmsmmm1m0m2smmmsmmm0msmmmm20m3t20tmmm10m32m1m0tmmm2mm0t32m0m132m0m1mmm320msmmmmm2mmm230t32m1m0smmmmmmtm31m0smmmsmmmmm310t321m0smmmsmmm10smmmm0smmmsmmm2m1m0mm321m0msmmm10msmmm0smmmsmmm2m1m0msmmmt32m1m0smmmmm3210smmmm0smmmsmmm10smmmsmmm0smmmsmmm1m20smmmm0smmmsmmm0t320smmmsmmm10smmmsmmm0msmmm20smmmsmmm10msmmmm320smmmsmmm10smmmsmmm0smmmsmmm02m1smmmsmmm2smmm1smmmsmmmt320smmmm10smmmsmmm0smmmsmmm02m1smmmsmmm2m1msmmm3smmm20smmmsmmm10smmmsmmmsmmm10tmmm0t32mmm32m0m1smmmsmmm2mmt32m1m0mmm320smmmm10smmmsmmm0smmmsmmm1m0smmmsmmmt120m32m1m0mmm0m321m0m3mmm2m1mm0m320m31m0msmmmm10m3210msmmm0smmmsmmm10msmmm0smmmsmmm1m0m2smmmsmmm0m3smmm20smmmsmmm10smmmsmmmsmmm120m3mmm0m320msmmm10msmmm0smmmsmmm1m0msmmmm20tmmtmtmmt1m0m2m31m0mmmt10mm0m32mm2m1mmm10mt310t3mmm310mmt03mmm03mm31m0smmmm2m1m0smmmm1mtm0m2m3mm0tmm310t310smmmsmmm0msmmm21mmm310msmmm0smmmsmmm21m0msmmm10msmmm0msmmmt31m0smmmsmmm2m1m0mm310smmmsmmm0smmmsmmm210smmmm0smmmsmmm10smmmsmmm0smmmsmmm0t310msmmmmm310smmmsmmm0smmmsmmm20m1smmmsmmmmt310smmmsmmm0smmmsmmm210smmmsmmm0msmmm10msmmmm3smmm210smmmsmmm0smmmsmmm10smmmsmmm0smmmsmmm21t0mm032m1mmm321m0smmmm10smmmm0smmmsmmm2m1m0mm0mt321mmmm3210smmmsmmm0smmmsmmm0m1smmmsmmm20m1msmmmm10mtm310smmmsmmm0msmmm21mmmm20m1m3210mmmmmmt310m31m0m31m0msmmm2m1m0msmmm2m1m0m3mm0m310m310smmmsmmm0smmmsmmm210msmmm0smmmsmmm10smmmsmmm0smmmsmmm0msmmm210m321m0msmmm10msmmm0smmmsmmm2m1m0msmmm0m3210smmmsmmm0smmmsmmm10smmmsmmm0smmmsmmm210msmmm0smmmsmmm10smmmsmmm0smmmsmmm10m310msmmm0smmmsmmm21m0msmmm10msmmm0msmmm0m310smmmsmmm0smmmsmmm20m1smmmsmmmm210m31mmm0m231m0m321m0msmmm0m1smmmsmmm2mmm310m32m1mmmmm10m3mmmm0m3t0m30tm30msmmmmt30msmmmm30smmmsmmm20smmmsmmm0m1smmmsmmm20mtm320msmmmmmmt0m30m3smmm2smmm10smmmsmmm0smmmsmmm20m320smmmsmmm10smmmsmmm0msmmm20smmmsmmm10msmmmm10m310msmmmmmmm20mtmt320m320msmmmmmmmmm"
theorem cC101 : scC10.run [] [] tC101 nC101 = true := by decide +kernel

end AK
