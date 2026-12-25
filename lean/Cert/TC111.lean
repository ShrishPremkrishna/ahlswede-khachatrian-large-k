import Cert.TC110

/-! # The search tree of box C11, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC110 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmAEmCmmmmmmmmmmmEAECDBAECDBEAAmAmCDBmmmmACBmmmmAmAmmmmmmAECmmmAEmmmmmmmBAEmmmCEmDmmEAmmmmmmm"
noncomputable def fC110a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC110b : Tr × Tr := (tieT% scC11 5 3 "Amm", tieT% scC11 5 4 "m")
noncomputable def fC110c : Tr × Tr := (tieT% scC11 5 5 "Amm", tieT% scC11 5 6 "m")
noncomputable def fC110d : Tr × Tr := (tieT% scC11 5 7 "Amm", tieT% scC11 5 8 "m")
noncomputable def fC110e : Tr × Tr := (tieT% scC11 5 9 "Amm", tieT% scC11 5 10 "m")
theorem rC110 : qC110.run scC11 [] aC110 [fC110a, fC110b, fC110c, fC110d, fC110e] = true := by decide +kernel

noncomputable def aC111 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmAECmBABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC111a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC111b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC111c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC111d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC111e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC111 : qC111.run scC11 [] aC111 [fC111a, fC111b, fC111c, fC111d, fC111e] = true := by decide +kernel

noncomputable def aC112 : Tr := tieT% scC11 5 0 "Amm"
noncomputable def fC112a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "m")
noncomputable def fC112b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC112c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC112d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC112e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC112 : qC112.run scC11 [] aC112 [fC112a, fC112b, fC112c, fC112d, fC112e] = true := by decide +kernel

noncomputable def aC113 : Tr := tieT% scC11 5 0 "AmECmCEmDmDACEmDACEmDAAmCmmmmmmmmmmmEBAEAEBmBmBmAAmEmmmmmmmBCCmABECmABECmAAmEmmmmmmmmmCDDmACEDmBACEDmBCAAmmmmmmmmmmmmDAECDBAECDBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC113a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC113b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC113c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC113d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC113e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC113 : qC113.run scC11 [] aC113 [fC113a, fC113b, fC113c, fC113d, fC113e] = true := by decide +kernel

noncomputable def aC114 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmDmmmmmmmmmmmEAECDBAECDBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC114a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC114b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC114c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC114d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC114e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC114 : qC114.run scC11 [] aC114 [fC114a, fC114b, fC114c, fC114d, fC114e] = true := by decide +kernel

noncomputable def aC115 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC115a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC115b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC115c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC115d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC115e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC115 : qC115.run scC11 [] aC115 [fC115a, fC115b, fC115c, fC115d, fC115e] = true := by decide +kernel

noncomputable def aC116 : Tr := tieT% scC11 5 0 "Amm"
noncomputable def fC116a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "m")
noncomputable def fC116b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC116c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC116d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC116e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC116 : qC116.run scC11 [] aC116 [fC116a, fC116b, fC116c, fC116d, fC116e] = true := by decide +kernel

noncomputable def aC117 : Tr := tieT% scC11 5 0 "AmEDmDEmADEmADEmAAmDmmmmmmmmEBAEAEBmBmBmAAmEmmmmmmmBCDmDCmADECmBADCmEBDAAmmmmmmmmmmmmmCDDmABCDmEABCDmEAAmCmmmmmmmmmmmDADCEBADCEBDCAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC117a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC117b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC117c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC117d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC117e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC117 : qC117.run scC11 [] aC117 [fC117a, fC117b, fC117c, fC117d, fC117e] = true := by decide +kernel

noncomputable def aC118 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmAmCmmACmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC118a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC118b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC118c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC118d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC118e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC118 : qC118.run scC11 [] aC118 [fC118a, fC118b, fC118c, fC118d, fC118e] = true := by decide +kernel

noncomputable def aC119 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmADCmBADCmBEmEEEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDBEmACDBEmCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmAmmmmmmmACmmmmmmmEmCmmmmmm"
noncomputable def fC119a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC119b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC119c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC119d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC119e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC119 : qC119.run scC11 [] aC119 [fC119a, fC119b, fC119c, fC119d, fC119e] = true := by decide +kernel

noncomputable def aC1110 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABECmDAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmAmDmmADmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1110a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1110b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1110c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1110d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1110e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1110 : qC1110.run scC11 [] aC1110 [fC1110a, fC1110b, fC1110c, fC1110d, fC1110e] = true := by decide +kernel

noncomputable def aC1111 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1111a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC1111b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1111c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC1111 : qC1111.run scC11 [] aC1111 [fC1111a, fC1111b, fC1111c] = true := by decide +kernel

noncomputable def aC1112 : Tr := tieT% scC11 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1112a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1112b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1112 : qC1112.run scC11 [] aC1112 [fC1112a, fC1112b] = true := by decide +kernel

noncomputable def aC1113 : Tr := tieT% scC11 3 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1113a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "m")
noncomputable def fC1113b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1113c : Tr × Tr := (tieT% scC11 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC11 3 6 "m")
theorem rC1113 : qC1113.run scC11 [qC1112] aC1113 [fC1113a, fC1113b, fC1113c] = true := by decide +kernel

noncomputable def aC1114 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1114a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC1114b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1114c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC1114 : qC1114.run scC11 [] aC1114 [fC1114a, fC1114b, fC1114c] = true := by decide +kernel

noncomputable def aC1115 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmAECmBABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAEDCBAECDBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1115a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1115b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1115c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1115d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1115e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1115 : qC1115.run scC11 [] aC1115 [fC1115a, fC1115b, fC1115c, fC1115d, fC1115e] = true := by decide +kernel

noncomputable def aC1116 : Tr := tieT% scC11 5 0 "Amm"
noncomputable def fC1116a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "m")
noncomputable def fC1116b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1116c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1116d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1116e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1116 : qC1116.run scC11 [] aC1116 [fC1116a, fC1116b, fC1116c, fC1116d, fC1116e] = true := by decide +kernel

noncomputable def aC1117 : Tr := tieT% scC11 5 0 "AmECmCEmDmDACEmDACEmDAAmCmmmmmmmmmmmEBAEAEBmBmBmAAmEmmmmmmmBCCmABECmABECmAAmEmmmmmmmmmCDDmACEDmBACEDmBCAAmmmmmmmmmmmmDAECDBAECDBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1117a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1117b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1117c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1117d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1117e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1117 : qC1117.run scC11 [] aC1117 [fC1117a, fC1117b, fC1117c, fC1117d, fC1117e] = true := by decide +kernel

noncomputable def aC1118 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1118a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1118b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1118c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1118d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1118e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1118 : qC1118.run scC11 [] aC1118 [fC1118a, fC1118b, fC1118c, fC1118d, fC1118e] = true := by decide +kernel

noncomputable def aC1119 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1119a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1119b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1119c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1119d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1119e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1119 : qC1119.run scC11 [] aC1119 [fC1119a, fC1119b, fC1119c, fC1119d, fC1119e] = true := by decide +kernel

noncomputable def aC1120 : Tr := tieT% scC11 5 0 "Amm"
noncomputable def fC1120a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "m")
noncomputable def fC1120b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1120c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1120d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1120e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1120 : qC1120.run scC11 [] aC1120 [fC1120a, fC1120b, fC1120c, fC1120d, fC1120e] = true := by decide +kernel

noncomputable def aC1121 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1121a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1121b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1121c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1121d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1121e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1121 : qC1121.run scC11 [] aC1121 [fC1121a, fC1121b, fC1121c, fC1121d, fC1121e] = true := by decide +kernel

noncomputable def aC1122 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmAmCmmACmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1122a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1122b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1122c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1122d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1122e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1122 : qC1122.run scC11 [] aC1122 [fC1122a, fC1122b, fC1122c, fC1122d, fC1122e] = true := by decide +kernel

noncomputable def aC1123 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmEmEEEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDBEmACDBEmCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmAmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1123a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1123b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1123c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1123d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1123e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1123 : qC1123.run scC11 [] aC1123 [fC1123a, fC1123b, fC1123c, fC1123d, fC1123e] = true := by decide +kernel

noncomputable def aC1124 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmAmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC1124a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1124b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1124c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1124d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1124e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1124 : qC1124.run scC11 [] aC1124 [fC1124a, fC1124b, fC1124c, fC1124d, fC1124e] = true := by decide +kernel

noncomputable def aC1125 : Tr := tieT% scC11 2 0 "Amm"
noncomputable def fC1125a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1125b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1125 : qC1125.run scC11 [] aC1125 [fC1125a, fC1125b] = true := by decide +kernel

noncomputable def aC1126 : Tr := tieT% scC11 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1126a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1126b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1126 : qC1126.run scC11 [] aC1126 [fC1126a, fC1126b] = true := by decide +kernel

noncomputable def aC1127 : Tr := tieT% scC11 3 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1127a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "m")
noncomputable def fC1127b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1127c : Tr × Tr := (tieT% scC11 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC11 3 6 "m")
theorem rC1127 : qC1127.run scC11 [qC1126] aC1127 [fC1127a, fC1127b, fC1127c] = true := by decide +kernel

noncomputable def aC1128 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1128a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC1128b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1128c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC1128 : qC1128.run scC11 [] aC1128 [fC1128a, fC1128b, fC1128c] = true := by decide +kernel

noncomputable def aC1129 : Tr := tieT% scC11 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1129a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1129b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1129 : qC1129.run scC11 [] aC1129 [fC1129a, fC1129b] = true := by decide +kernel

noncomputable def aC1130 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1130a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC1130b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1130c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC1130 : qC1130.run scC11 [] aC1130 [fC1130a, fC1130b, fC1130c] = true := by decide +kernel

noncomputable def aC1131 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1131a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC1131b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC1131c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC1131 : qC1131.run scC11 [] aC1131 [fC1131a, fC1131b, fC1131c] = true := by decide +kernel

noncomputable def aC1132 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmADCEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmAmEmmADmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1132a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1132b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1132c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1132d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1132e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1132 : qC1132.run scC11 [] aC1132 [fC1132a, fC1132b, fC1132c, fC1132d, fC1132e] = true := by decide +kernel

noncomputable def aC1133 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEADCmBEABECmDAAmEmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACEDBACEDBCDAAmAmmmAmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC1133a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1133b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1133c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1133d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1133e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1133 : qC1133.run scC11 [] aC1133 [fC1133a, fC1133b, fC1133c, fC1133d, fC1133e] = true := by decide +kernel

noncomputable def aC1134 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmADCmBABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBDAAmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1134a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1134b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1134c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1134d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1134e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1134 : qC1134.run scC11 [] aC1134 [fC1134a, fC1134b, fC1134c, fC1134d, fC1134e] = true := by decide +kernel

noncomputable def aC1135 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADECBADCEBDAAmAmCmmAEmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1135a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1135b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC1135c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC1135d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC1135e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC1135 : qC1135.run scC11 [] aC1135 [fC1135a, fC1135b, fC1135c, fC1135d, fC1135e] = true := by decide +kernel

noncomputable def aC1136 : Tr := tieT% scC11 5 0 "AmBAABCmEmmBCmEmmBCmCCEmmmmAAmAmCmCCCCEmEEEEmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmAEmCmmmmmmmmmmmEAECDBAECDBEAAmAmCDBmmmmACBmmmmAmAmmBAmmmmmmAECmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmmmmmm"
noncomputable def fC1136a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC1136b : Tr × Tr := (tieT% scC11 5 3 "AmCmCEmmm", tieT% scC11 5 4 "m")
noncomputable def fC1136c : Tr × Tr := (tieT% scC11 5 5 "Amm", tieT% scC11 5 6 "m")
noncomputable def fC1136d : Tr × Tr := (tieT% scC11 5 7 "Amm", tieT% scC11 5 8 "m")
noncomputable def fC1136e : Tr × Tr := (tieT% scC11 5 9 "Amm", tieT% scC11 5 10 "m")
theorem rC1136 : qC1136.run scC11 [] aC1136 [fC1136a, fC1136b, fC1136c, fC1136d, fC1136e] = true := by decide +kernel

noncomputable def aC1137 : Tr := tieT% scC11 1 0 "AmAAAAmAmmmmm"
noncomputable def fC1137a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1137 : qC1137.run scC11 [] aC1137 [fC1137a] = true := by decide +kernel

noncomputable def aC1138 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1138a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1138b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1138 : qC1138.run scC11 [] aC1138 [fC1138a, fC1138b] = true := by decide +kernel

noncomputable def aC1139 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1139a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1139b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1139 : qC1139.run scC11 [] aC1139 [fC1139a, fC1139b] = true := by decide +kernel

noncomputable def aC1140 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1140a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1140 : qC1140.run scC11 [] aC1140 [fC1140a] = true := by decide +kernel

noncomputable def aC1141 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1141a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1141b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1141 : qC1141.run scC11 [] aC1141 [fC1141a, fC1141b] = true := by decide +kernel

noncomputable def aC1142 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1142a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1142b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1142 : qC1142.run scC11 [] aC1142 [fC1142a, fC1142b] = true := by decide +kernel

noncomputable def aC1143 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1143a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1143b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1143 : qC1143.run scC11 [] aC1143 [fC1143a, fC1143b] = true := by decide +kernel

noncomputable def aC1144 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1144a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1144b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1144 : qC1144.run scC11 [] aC1144 [fC1144a, fC1144b] = true := by decide +kernel

noncomputable def aC1145 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1145a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1145b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1145 : qC1145.run scC11 [] aC1145 [fC1145a, fC1145b] = true := by decide +kernel

noncomputable def aC1146 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1146a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1146b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1146 : qC1146.run scC11 [] aC1146 [fC1146a, fC1146b] = true := by decide +kernel

noncomputable def aC1147 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1147a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1147b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1147 : qC1147.run scC11 [] aC1147 [fC1147a, fC1147b] = true := by decide +kernel

noncomputable def aC1148 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1148a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1148b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1148 : qC1148.run scC11 [] aC1148 [fC1148a, fC1148b] = true := by decide +kernel

noncomputable def aC1149 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1149a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1149b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1149 : qC1149.run scC11 [] aC1149 [fC1149a, fC1149b] = true := by decide +kernel

noncomputable def aC1150 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1150a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1150 : qC1150.run scC11 [] aC1150 [fC1150a] = true := by decide +kernel

noncomputable def aC1151 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1151a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1151b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1151 : qC1151.run scC11 [] aC1151 [fC1151a, fC1151b] = true := by decide +kernel

noncomputable def aC1152 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1152a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1152b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1152 : qC1152.run scC11 [] aC1152 [fC1152a, fC1152b] = true := by decide +kernel

noncomputable def aC1153 : Tr := tieT% scC11 2 0 "AAmAmBBmBmBAmmAAmAmBmmABmBmmBmBmmmBAABmBmBmAABmAmmBmAmmmmmBABAsABBAAtm0AmmmtmBAmmAmmABmtmmmAAmtmAmBmmBAmmAmBmmBAmmmBBAtBAAmmmmAmmmAtBmAAmmmBAmmAmmBmmABtBAAmmmmAmmmBBmmmBAABBmtmAmmmBAmBtmmtmmAmBtmmttttA0BttBA0q0;m0q0;mA0q1;m0q1;q1;Am0BmB0mAmmmmAm0Bm0mmmB0Aq2;mAmq3;tm0mmm0BBmtA0tmBmmq4;0mmA0Bm0mmmmBtA0mq5;0mtmBmm0mA0mmBmmmBmttA0Bq6;q7;m0Bq8;q9;Bmq10;Am0BmB0mAmmmmAm0Bm0mmmAm0BmB0mAmmmmAm0Bm0mmmmmBABmAmmmABAmmABmtttA0ttmBmmBmAmmBmttA0tmBmmq11;0mmA0Bmmmmm0mmA0Bm0mmmmmmmBmtmAmmAAmAmtBtBtB0AmmAmtB0Aq12;mAmq13;mmm0mmmmmmBABtABttA0mBttA0mq14;0mtmBmm0mA0mmBmm0mAmmm0mttmBmmBmAmm0mA0mmBm0mm0mAmmmttmBmmBmAmmA0mmBm0mmmtAmmBmmmABBABAmBmmAmBmmBmAAmmmAAmBBmmmABmmBmmmBBAAmmmAABmmBmmBmmBAAmBmmBmmmBmBAAmmmAAmBmmAmmAmmBmABABmmmmBmAmmAmm"
noncomputable def fC1153a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "BmBmm")
noncomputable def fC1153b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "Amm")
theorem rC1153 : qC1153.run scC11 [qC1138, qC1139, qC1140, qC1141, qC1142, qC1143, qC1144, qC1145, qC1146, qC1147, qC1148, qC1149, qC1150, qC1151, qC1152] aC1153 [fC1153a, fC1153b] = true := by decide +kernel

noncomputable def aC1154 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1154a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1154b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1154 : qC1154.run scC11 [] aC1154 [fC1154a, fC1154b] = true := by decide +kernel

noncomputable def aC1155 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1155a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1155b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1155 : qC1155.run scC11 [] aC1155 [fC1155a, fC1155b] = true := by decide +kernel

noncomputable def aC1156 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1156a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1156 : qC1156.run scC11 [] aC1156 [fC1156a] = true := by decide +kernel

noncomputable def aC1157 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1157a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1157b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1157 : qC1157.run scC11 [] aC1157 [fC1157a, fC1157b] = true := by decide +kernel

noncomputable def aC1158 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1158a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1158b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1158 : qC1158.run scC11 [] aC1158 [fC1158a, fC1158b] = true := by decide +kernel

noncomputable def aC1159 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1159a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1159b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1159 : qC1159.run scC11 [] aC1159 [fC1159a, fC1159b] = true := by decide +kernel

noncomputable def aC1160 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1160a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1160b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1160 : qC1160.run scC11 [] aC1160 [fC1160a, fC1160b] = true := by decide +kernel

noncomputable def aC1161 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1161a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1161b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1161 : qC1161.run scC11 [] aC1161 [fC1161a, fC1161b] = true := by decide +kernel

noncomputable def aC1162 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1162a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1162b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1162 : qC1162.run scC11 [] aC1162 [fC1162a, fC1162b] = true := by decide +kernel

noncomputable def aC1163 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1163a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1163b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1163 : qC1163.run scC11 [] aC1163 [fC1163a, fC1163b] = true := by decide +kernel

noncomputable def aC1164 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1164a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1164b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1164 : qC1164.run scC11 [] aC1164 [fC1164a, fC1164b] = true := by decide +kernel

noncomputable def aC1165 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1165a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1165b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1165 : qC1165.run scC11 [] aC1165 [fC1165a, fC1165b] = true := by decide +kernel

noncomputable def aC1166 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1166a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1166b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1166 : qC1166.run scC11 [] aC1166 [fC1166a, fC1166b] = true := by decide +kernel

noncomputable def aC1167 : Tr := tieT% scC11 2 0 "AmAABmBBBBAAmmmmmmmmm"
noncomputable def fC1167a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC1167b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC1167 : qC1167.run scC11 [] aC1167 [fC1167a, fC1167b] = true := by decide +kernel

noncomputable def aC1168 : Tr := tieT% scC11 2 0 "AAmAmBBmBmBAmmAAmAmBmmABmBmmBmBmmmBAABmBmBmAABmAmmBmAmmmmmBABAsABBAAtm0AmmmtmBAmmAmmABmtmmmAAmtmAmBmmBAmmAmBmmBAmmmBBAtBAAmmmmAmmmAtBmAAmmmBAmmAmmBmmABtBAAmmmmAmmmBBmmmBAABBmtmAmmmBAmBtmmtmmAmBtmmttttA0BttBA0q0;m0q0;mA0q1;m0q1;q1;Am0BmB0mAmmmmAm0Bm0mmmB0Aq2;mAmq3;tm0mmm0BBmtA0tmBmmq4;0mmA0BmmmmBtA0mq5;0mtmBmm0mA0mmBmmmBmttA0Bq6;q7;m0Bq8;q9;Bmq10;Am0BmB0mAmmmmAm0Bm0mmmAm0BmB0mAmmmmAm0Bm0mmmmmBABmAmmmABAmmABmtttA0ttmBmmBmAmmBmttA0tmBmmq11;0mmA0Bmmmmm0mmA0Bm0mmmmmmmBmtmAmmAAmAmtBtBtB0AmmAmtB0AmmAmq12;mmm0mmmmmmBABtABttA0mBttA0mq13;0mtmBmm0mA0mmBmm0mAmmm0mtmBmm0mA0mmBm0mm0mAmmmttmBmmBmAmmA0mmBm0mmmtAmmBmmmABBABAmBmmAmBmmBmAAmmmAAmBBmmmABmmBmmmBBAAmmmAABmmBmmBmmBAAmBmmBmmmBmBAAmmmAAmBmmAmmAmmBmABABmmmmBmAmmAmm"
noncomputable def fC1168a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "BmBmm")
noncomputable def fC1168b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "Amm")
theorem rC1168 : qC1168.run scC11 [qC1154, qC1155, qC1156, qC1157, qC1158, qC1159, qC1160, qC1161, qC1162, qC1163, qC1164, qC1165, qC1166, qC1167] aC1168 [fC1168a, fC1168b] = true := by decide +kernel

noncomputable def aC1169 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1169a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1169 : qC1169.run scC11 [] aC1169 [fC1169a] = true := by decide +kernel

noncomputable def aC1170 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1170a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1170 : qC1170.run scC11 [] aC1170 [fC1170a] = true := by decide +kernel

noncomputable def aC1171 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1171a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1171 : qC1171.run scC11 [] aC1171 [fC1171a] = true := by decide +kernel

noncomputable def aC1172 : Tr := tieT% scC11 1 0 "AmAAsAmAtmmmAAmAmtttA0ttA0q0;m0mq0;Ammmm0mttA0q1;m0mq2;AmmmAmmmmmAmmmm"
noncomputable def fC1172a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1172 : qC1172.run scC11 [qC1169, qC1170, qC1171] aC1172 [fC1172a] = true := by decide +kernel

noncomputable def aC1173 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1173a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1173 : qC1173.run scC11 [] aC1173 [fC1173a] = true := by decide +kernel

noncomputable def aC1174 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1174a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1174 : qC1174.run scC11 [] aC1174 [fC1174a] = true := by decide +kernel

noncomputable def aC1175 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1175a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1175 : qC1175.run scC11 [] aC1175 [fC1175a] = true := by decide +kernel

noncomputable def aC1176 : Tr := tieT% scC11 1 0 "AmAAsAAtmAmmAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC1176a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1176 : qC1176.run scC11 [qC1173, qC1174, qC1175] aC1176 [fC1176a] = true := by decide +kernel

noncomputable def aC1177 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1177a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1177 : qC1177.run scC11 [] aC1177 [fC1177a] = true := by decide +kernel

noncomputable def aC1178 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1178a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1178 : qC1178.run scC11 [] aC1178 [fC1178a] = true := by decide +kernel

noncomputable def aC1179 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1179a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1179 : qC1179.run scC11 [] aC1179 [fC1179a] = true := by decide +kernel

noncomputable def aC1180 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1180a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1180 : qC1180.run scC11 [] aC1180 [fC1180a] = true := by decide +kernel

noncomputable def aC1181 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1181a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1181 : qC1181.run scC11 [] aC1181 [fC1181a] = true := by decide +kernel

noncomputable def aC1182 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1182a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1182 : qC1182.run scC11 [] aC1182 [fC1182a] = true := by decide +kernel

noncomputable def aC1183 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1183a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1183 : qC1183.run scC11 [] aC1183 [fC1183a] = true := by decide +kernel

noncomputable def aC1184 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1184a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1184 : qC1184.run scC11 [] aC1184 [fC1184a] = true := by decide +kernel

noncomputable def aC1185 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1185a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1185 : qC1185.run scC11 [] aC1185 [fC1185a] = true := by decide +kernel

noncomputable def aC1186 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1186a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1186 : qC1186.run scC11 [] aC1186 [fC1186a] = true := by decide +kernel

noncomputable def aC1187 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1187a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1187 : qC1187.run scC11 [] aC1187 [fC1187a] = true := by decide +kernel

noncomputable def aC1188 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1188a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1188 : qC1188.run scC11 [] aC1188 [fC1188a] = true := by decide +kernel

noncomputable def aC1189 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1189a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1189 : qC1189.run scC11 [] aC1189 [fC1189a] = true := by decide +kernel

noncomputable def aC1190 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1190a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1190 : qC1190.run scC11 [] aC1190 [fC1190a] = true := by decide +kernel

noncomputable def aC1191 : Tr := tieT% scC11 1 0 "AmAAAAmAmmmmm"
noncomputable def fC1191a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1191 : qC1191.run scC11 [] aC1191 [fC1191a] = true := by decide +kernel

noncomputable def aC1192 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1192a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1192 : qC1192.run scC11 [] aC1192 [fC1192a] = true := by decide +kernel

noncomputable def aC1193 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1193a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1193 : qC1193.run scC11 [] aC1193 [fC1193a] = true := by decide +kernel

noncomputable def aC1194 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1194a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1194 : qC1194.run scC11 [] aC1194 [fC1194a] = true := by decide +kernel

noncomputable def aC1195 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1195a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1195 : qC1195.run scC11 [] aC1195 [fC1195a] = true := by decide +kernel

noncomputable def aC1196 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1196a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1196 : qC1196.run scC11 [] aC1196 [fC1196a] = true := by decide +kernel

noncomputable def aC1197 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1197a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1197 : qC1197.run scC11 [] aC1197 [fC1197a] = true := by decide +kernel

noncomputable def aC1198 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1198a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1198 : qC1198.run scC11 [] aC1198 [fC1198a] = true := by decide +kernel

noncomputable def aC1199 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC1199a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC1199 : qC1199.run scC11 [] aC1199 [fC1199a] = true := by decide +kernel

noncomputable def aC11100 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11100a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11100 : qC11100.run scC11 [] aC11100 [fC11100a] = true := by decide +kernel

noncomputable def aC11101 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11101a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11101 : qC11101.run scC11 [] aC11101 [fC11101a] = true := by decide +kernel

noncomputable def aC11102 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11102a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11102 : qC11102.run scC11 [] aC11102 [fC11102a] = true := by decide +kernel

noncomputable def aC11103 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11103a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11103 : qC11103.run scC11 [] aC11103 [fC11103a] = true := by decide +kernel

noncomputable def aC11104 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11104a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11104 : qC11104.run scC11 [] aC11104 [fC11104a] = true := by decide +kernel

noncomputable def aC11105 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11105a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11105 : qC11105.run scC11 [] aC11105 [fC11105a] = true := by decide +kernel

noncomputable def aC11106 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11106a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11106 : qC11106.run scC11 [] aC11106 [fC11106a] = true := by decide +kernel

noncomputable def aC11107 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11107a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11107 : qC11107.run scC11 [] aC11107 [fC11107a] = true := by decide +kernel

noncomputable def aC11108 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11108a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11108 : qC11108.run scC11 [] aC11108 [fC11108a] = true := by decide +kernel

noncomputable def aC11109 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11109a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11109 : qC11109.run scC11 [] aC11109 [fC11109a] = true := by decide +kernel

noncomputable def aC11110 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11110a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11110 : qC11110.run scC11 [] aC11110 [fC11110a] = true := by decide +kernel

noncomputable def aC11111 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11111a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11111 : qC11111.run scC11 [] aC11111 [fC11111a] = true := by decide +kernel

noncomputable def aC11112 : Tr := tieT% scC11 1 0 "Amm"
noncomputable def fC11112a : Tr × Tr := (tieT% scC11 1 1 "m", tieT% scC11 1 2 "m")
theorem rC11112 : qC11112.run scC11 [] aC11112 [fC11112a] = true := by decide +kernel

noncomputable def aC11113 : Tr := tieT% scC11 5 0 "AmCmCBmBDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC11113a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "m")
noncomputable def fC11113b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11113c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11113d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11113e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11113 : qC11113.run scC11 [] aC11113 [fC11113a, fC11113b, fC11113c, fC11113d, fC11113e] = true := by decide +kernel

noncomputable def aC11114 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBAEDmCBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAEDCBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC11114a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11114b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11114c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11114d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11114e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11114 : qC11114.run scC11 [] aC11114 [fC11114a, fC11114b, fC11114c, fC11114d, fC11114e] = true := by decide +kernel

noncomputable def aC11115 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABDEmCABCEmDAAmCmmmmmmmmmmmEAEDCBAEDCBECAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC11115a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11115b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11115c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11115d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11115e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11115 : qC11115.run scC11 [] aC11115 [fC11115a, fC11115b, fC11115c, fC11115d, fC11115e] = true := by decide +kernel

noncomputable def aC11116 : Tr := tieT% scC11 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC11116a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "m")
noncomputable def fC11116b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11116c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11116d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11116e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11116 : qC11116.run scC11 [] aC11116 [fC11116a, fC11116b, fC11116c, fC11116d, fC11116e] = true := by decide +kernel

noncomputable def aC11117 : Tr := tieT% scC11 5 0 "AmDCmCDmEmEACDmEACDmEAAmCmmmmmmmmmmmDEEmADEmADEmAAmDmmmmmmmEBBmADEBmADEBmEDAAmmmmmmmmmmmBCCmAEDCmBADCmEBEAAmDmmmmmmmmmmmmCADCEBADCEBDCAAmAmEmmmAmmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC11117a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11117b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11117c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11117d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11117e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11117 : qC11117.run scC11 [] aC11117 [fC11117a, fC11117b, fC11117c, fC11117d, fC11117e] = true := by decide +kernel

noncomputable def aC11118 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADCEBADCEBDCAAmAmEmmmAmmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC11118a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11118b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11118c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11118d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11118e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11118 : qC11118.run scC11 [] aC11118 [fC11118a, fC11118b, fC11118c, fC11118d, fC11118e] = true := by decide +kernel

noncomputable def aC11119 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCDAAmAmmmAmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC11119a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11119b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11119c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11119d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11119e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11119 : qC11119.run scC11 [] aC11119 [fC11119a, fC11119b, fC11119c, fC11119d, fC11119e] = true := by decide +kernel

noncomputable def aC11120 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmAmDmmAEmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC11120a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11120b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11120c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11120d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11120e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11120 : qC11120.run scC11 [] aC11120 [fC11120a, fC11120b, fC11120c, fC11120d, fC11120e] = true := by decide +kernel

noncomputable def aC11121 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC11121a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC11121b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC11121c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC11121 : qC11121.run scC11 [] aC11121 [fC11121a, fC11121b, fC11121c] = true := by decide +kernel

noncomputable def aC11122 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC11122a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC11122b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC11122c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC11122 : qC11122.run scC11 [] aC11122 [fC11122a, fC11122b, fC11122c] = true := by decide +kernel

end AK
