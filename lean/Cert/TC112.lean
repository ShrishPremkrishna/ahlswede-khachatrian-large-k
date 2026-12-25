import Cert.TC110

/-! # The search tree of box C11, part 2, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC11123 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABECmDAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACEDBACEDBCDAAmAmmmAmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC11123a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11123b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11123c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11123d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11123e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11123 : qC11123.run scC11 [] aC11123 [fC11123a, fC11123b, fC11123c, fC11123d, fC11123e] = true := by decide +kernel

noncomputable def aC11124 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCEAAmAmmmAmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC11124a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11124b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11124c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11124d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11124e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11124 : qC11124.run scC11 [] aC11124 [fC11124a, fC11124b, fC11124c, fC11124d, fC11124e] = true := by decide +kernel

noncomputable def aC11125 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADCEBADCEBDEAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC11125a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11125b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11125c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11125d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11125e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11125 : qC11125.run scC11 [] aC11125 [fC11125a, fC11125b, fC11125c, fC11125d, fC11125e] = true := by decide +kernel

noncomputable def aC11126 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADECBADCEBDAAmAmCmmAEmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC11126a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11126b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11126c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11126d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11126e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11126 : qC11126.run scC11 [] aC11126 [fC11126a, fC11126b, fC11126c, fC11126d, fC11126e] = true := by decide +kernel

noncomputable def aC11127 : Tr := tieT% scC11 2 0 "AmBAABmBmBmAAmAmmmmmBABABBAAAmmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmABAmmmBmAmmm"
noncomputable def fC11127a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "BmBmm")
noncomputable def fC11127b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC11127 : qC11127.run scC11 [] aC11127 [fC11127a, fC11127b] = true := by decide +kernel

noncomputable def aC11128 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBABABBAAAmmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmABAmmmBmAmmm"
noncomputable def fC11128a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC11128b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC11128c : Tr × Tr := (tieT% scC11 3 5 "AmBAABmBmBmABmAq0;tmABmtAmmmmmmmBABABABAq0;BAtABttmtmABmmmBtABmmmAmtmmmttmmmtmBtmBmmmAmAmttBBmmmmmtmBAttmBmmtBmmmmmttAAtmBmBmtmAmmBmmBmAmmABmABmtABmmmmmBmmAAmAmmBmmAtmmtBAtmBAtmAmBmmBmtmAmmmtmBmmmABtAmtBmmmmmBBmABmtmmmtmBAmBmmmBAtmABtmABmmmmmmAAtmBmBmtmAmmBmmBmAmmAmBAmmmBmABAmmmBmAmmmBmABAmmmBmAmmm", tieT% scC11 3 6 "m")
theorem rC11128 : qC11128.run scC11 [qC11127] aC11128 [fC11128a, fC11128b, fC11128c] = true := by decide +kernel

noncomputable def aC11129 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC11129a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC11129b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC11129c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC11129 : qC11129.run scC11 [] aC11129 [fC11129a, fC11129b, fC11129c] = true := by decide +kernel

noncomputable def aC11130 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBEAAmAmCmmACmmmmmmmmAEmmmmmmmEmCmmmmmm"
noncomputable def fC11130a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "EmEmm")
noncomputable def fC11130b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11130c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11130d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11130e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11130 : qC11130.run scC11 [] aC11130 [fC11130a, fC11130b, fC11130c, fC11130d, fC11130e] = true := by decide +kernel

noncomputable def aC11131 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmAECDmBACEDmBEAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBEDAAmAmmmAmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC11131a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11131b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11131c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11131d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11131e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11131 : qC11131.run scC11 [] aC11131 [fC11131a, fC11131b, fC11131c, fC11131d, fC11131e] = true := by decide +kernel

noncomputable def aC11132 : Tr := tieT% scC11 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC11132a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC11132b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC11132 : qC11132.run scC11 [] aC11132 [fC11132a, fC11132b] = true := by decide +kernel

noncomputable def aC11133 : Tr := tieT% scC11 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC11133a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "m")
noncomputable def fC11133b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC11133 : qC11133.run scC11 [] aC11133 [fC11133a, fC11133b] = true := by decide +kernel

noncomputable def aC11134 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABECmDAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACEDBACDEBCAAmAmDmmADmmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC11134a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11134b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11134c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11134d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11134e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11134 : qC11134.run scC11 [] aC11134 [fC11134a, fC11134b, fC11134c, fC11134d, fC11134e] = true := by decide +kernel

noncomputable def aC11135 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEAECmBDABDCmEAAmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCEAAmAmmmAmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC11135a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "EmEmm")
noncomputable def fC11135b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11135c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11135d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11135e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11135 : qC11135.run scC11 [] aC11135 [fC11135a, fC11135b, fC11135c, fC11135d, fC11135e] = true := by decide +kernel

noncomputable def aC11136 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBADEmCBCAAmDmmmmmmmmmmmmEADCEBADCEBDCAAmAmmmAmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC11136a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11136b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11136c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11136d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11136e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11136 : qC11136.run scC11 [] aC11136 [fC11136a, fC11136b, fC11136c, fC11136d, fC11136e] = true := by decide +kernel

noncomputable def aC11137 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmmmmmmmmmmEADCEBADCEBDAAmAmCmmACmmmmmmmmADmmmmmmmDmEmmmmmm"
noncomputable def fC11137a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11137b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11137c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11137d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11137e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11137 : qC11137.run scC11 [] aC11137 [fC11137a, fC11137b, fC11137c, fC11137d, fC11137e] = true := by decide +kernel

noncomputable def aC11138 : Tr := tieT% scC11 2 0 "AmBAABmBmBmAAmAmmmmmBABABBAAAmmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmABAmmmBmAmmm"
noncomputable def fC11138a : Tr × Tr := (tieT% scC11 2 1 "m", tieT% scC11 2 2 "BmBmm")
noncomputable def fC11138b : Tr × Tr := (tieT% scC11 2 3 "m", tieT% scC11 2 4 "m")
theorem rC11138 : qC11138.run scC11 [] aC11138 [fC11138a, fC11138b] = true := by decide +kernel

noncomputable def aC11139 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBABABBAAAmmAmBAmBmmmABABmmmmmAAmAmBmAmBmmABmAABmmmmmBAmAmmmBmBAmmAmmmBmABAmmmBmAmmm"
noncomputable def fC11139a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC11139b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC11139c : Tr × Tr := (tieT% scC11 3 5 "AmBAABmBmBmABmAq0;tmABmtAmmmmmmmBABABABAq0;BAtABttmtmABmmmBtABmmmAmtmmmttmmmtmBtmBmmmAmAmttBBmmmmmtmBAttmBmmtBmmmmmttAAtmBmBmtmAmmBmmBmAmmABmABmtABmmmmmBmmAAmAmmBmmAtmmtBAtmBAtmAmBmmBmtmAmmmtmBmmmABtAmtBmmmmmBBmABmtmmmtmBAmBmmmBAtmABtmABmmmmmmAAtmBmBmtmAmmBmmBmAmmAmBAmmmBmABAmmmBmAmmmBmABAmmmBmAmmm", tieT% scC11 3 6 "m")
theorem rC11139 : qC11139.run scC11 [qC11138] aC11139 [fC11139a, fC11139b, fC11139c] = true := by decide +kernel

noncomputable def aC11140 : Tr := tieT% scC11 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC11140a : Tr × Tr := (tieT% scC11 3 1 "m", tieT% scC11 3 2 "BmBmm")
noncomputable def fC11140b : Tr × Tr := (tieT% scC11 3 3 "m", tieT% scC11 3 4 "m")
noncomputable def fC11140c : Tr × Tr := (tieT% scC11 3 5 "m", tieT% scC11 3 6 "m")
theorem rC11140 : qC11140.run scC11 [] aC11140 [fC11140a, fC11140b, fC11140c] = true := by decide +kernel

noncomputable def aC11141 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAEDCBEAAmAmCmmACmmmmmmmmAEmmmmmmmEmCmmmmmm"
noncomputable def fC11141a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "DmDmm")
noncomputable def fC11141b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11141c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11141d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11141e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11141 : qC11141.run scC11 [] aC11141 [fC11141a, fC11141b, fC11141c, fC11141d, fC11141e] = true := by decide +kernel

noncomputable def aC11142 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmABECmAECmBAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBEAAmAmCmmACmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC11142a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11142b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11142c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11142d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11142e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11142 : qC11142.run scC11 [] aC11142 [fC11142a, fC11142b, fC11142c, fC11142d, fC11142e] = true := by decide +kernel

noncomputable def aC11143 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmEmEEEEmmmmmmmmBEABABCmCCEmEmCEmDmDDDAAmCmmmmmmmmmmmmmEAEBABEBAAmEAmmmEmmAmAmmmmBmBAmmmmmBmEmAmBmmmm"
noncomputable def fC11143a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11143b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11143c : Tr × Tr := (tieT% scC11 5 5 "Amm", tieT% scC11 5 6 "m")
noncomputable def fC11143d : Tr × Tr := (tieT% scC11 5 7 "Amm", tieT% scC11 5 8 "m")
noncomputable def fC11143e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11143 : qC11143.run scC11 [] aC11143 [fC11143a, fC11143b, fC11143c, fC11143d, fC11143e] = true := by decide +kernel

noncomputable def aC11144 : Tr := tieT% scC11 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBEAAmAmCmmACmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC11144a : Tr × Tr := (tieT% scC11 5 1 "m", tieT% scC11 5 2 "BmBmm")
noncomputable def fC11144b : Tr × Tr := (tieT% scC11 5 3 "m", tieT% scC11 5 4 "m")
noncomputable def fC11144c : Tr × Tr := (tieT% scC11 5 5 "m", tieT% scC11 5 6 "m")
noncomputable def fC11144d : Tr × Tr := (tieT% scC11 5 7 "m", tieT% scC11 5 8 "m")
noncomputable def fC11144e : Tr × Tr := (tieT% scC11 5 9 "m", tieT% scC11 5 10 "m")
theorem rC11144 : qC11144.run scC11 [] aC11144 [fC11144a, fC11144b, fC11144c, fC11144d, fC11144e] = true := by decide +kernel

noncomputable def tC110 : Tr := srch% scC11 nC110 "tstttttt131mm21m0m2mmm03tm0mm1mmtt3m2m1m01mm3m2m1m0mm3m2m1m0m3mm3m2m1m0m3mm13m2mm010mmm3m2m1m0mm13m1mm0m3m2m1mm13mm0m3m2mm1m0mm01tmmmmt1t30mm2mm30mm21mmm0tm03mmmtm3mm01t31m03mmm21m0m2mm1mm231t3mmm0t2mmmm1t3mmm0m3m2mm1m03mmmt3m2mm0t3m2mm3mm3m2mm3m02mm3mmtttm1mmt13mm0mtmm0131m0mm2mm3mmtmmt1t3t1mmm2tmmtmm30mm2mtm1mm0t3m0mm102mmmmt3mm3m2mm013t13mm0mm1t1mmm0t2mmmm2t1mm0t12mm3mm1mm2m3mm1tmtmmt0mm0mm0t3m2mm3mt2m1mmm3tmmtm2mmttm3mm33mm2m1mmtttm0tm2m1mmtm2mmt0t02m1tmtmmt12m0mmmt2mtt10mmmmmm22t0m2mmttt0mt20mmmm0mmmmmm20tmmm1mmt12tmt2mmmmmm020mm1tmm0mm2mmtt020tmmtm2mm10tmmm0mm2tmtmm1m0mm020tmmtmm10mm0mtmm2m1mm0t20tmmt2mm2mm10tmmtm2mm0tmmtmm20tmmtmm100mmm0mmt2tm2mm1m0mm2m1mmsttt131m0tm1mmm213mm0m3mm1mm0t03m2mm3mm03m2mm3m2mm3m2m1m0mm131tt3mmmm0ttt3m2mmmmmtmm1t2t2mmmm2mm20ttmmm23tm1mmm1mmt0tmmm0m31mm21mmm00ttt3m2mm3mm3mm3mm3tm0mm22mm1mmt3m12mm0m1mm3m2m11mm0m3mm1t31t3mmmt03mmm03mmm2t1m0m3mm13mm0mm1tm3mm03mtmmtm3mm31t3mmm0t1m3mmmt3mmm21t3mmm0t3mmm2mm0t12mmm1mm1mm0t03m2mm13m2mmm0t3m2mm3m1mm3tmm2tmm1mmt3tt1mm3m2mmtt3m2m1m0mmt3mmmm12t2tmm1m0mmtt32m1mm2mmmmt1t3mmm0tmmmtt1m0mmmm030m0m3mmm1tmt3mm33m2mmm0m3mmt3m2m1m0m3m2m1m0m3mmt3m2m1m0m1mm3m2m1m0mmt1t31tmm03mmtmm212mm0m3m2mmt1m0m3mm1m0mm301t3mm3mm3m2mm2tmmm213m2mm03tmmm23mm1mm1tm3mm03mmtmm0t030mm2m1mm3m2m1mm30tmmtmm20mm10mm0mmt3m12mm0mt1mmm023mm1mmm130t13tmmm3m2mm13mm3m2mmtt3mm3mmt31mm21mmm3m2mm2t013m2mm3mm32mm2m1mm012mm3tmmm3t2mmm2m1mmt1t3mmm03mm31mm21mmmt1m0m3m2mm1m0m3mm00t3tmm2m1mm3tmm2m1mm3ttm3mmt3m0mm3mm2t2mm0m3mm1tmtmmmt3m2m01mm0mm3t3mm3m2mm2tm3mm11mm02mm3m2mmtttt0131m0mm21mm1mm30mmmt0mmm1313m2mm0mm21m0mm1m0mm03m2mm13mmm0131ttt1mmmmm0ttt3mmmmmtm1mm2t0t12mmt3mmmm2m3mm1m0m20m3mm31mm1m0mmt1m0mm1m0m231m0mmmm0tt3m2m1mm3mm1mm3tm0mm2tmtmt3m0mmm1tm23mmm0mmt30mm2m1mm03m202mmm1tm1mm3mmm1t301tm3mm3mmtmm2t0mm12mm0mm1mtmm31t3mm3mm0t3mmmt3mm3mm21t2mmm0t2mmmtm3mm1tmm0mtmm0tt23tmmm1mm30mm2m1mm30t3mmmtmm20mtmm10mm0tmmmt3t3mmtt0mm3mmm022ttmmm3t1mmtt1mmmm1tmmt0mmtt0mmmm1t31m0mm21mtm0mmmtt1m30mm20mmmmmt0tmmmtt30mm20mm10mmmmmtt3mm13mmmt03m2mmm3m20tmmm11mm0m3mmt3m2m1m0m0mt3m2mm3m2m1m0mm3mt02mmm2m1mmt1t231t3mm3mm0tmmt1m3mmt3mmm01t3mmmtm2mmt32mm2mm3mmt1m0m1mm1m0m3mm3013m2mm1tm3mmm3mm21t2mmt2mmm0t2mmmt2mm3m2mm1tmm0tmmtmm0tt230mm0m0mm10mm0mm03m2m1mm23mm1mm30mm203mmtmm10mtmm0mmt3tm3m2mm2t3mmm1tm1mm0mm3t3m2m0mmt0mmm2t30mmmt32mmmm11m3mm0tmt0mmm0tmmm131t3mm3mmt0mtmmt0m3mm0mm2t01mm2t1mm3mm3mmt01mm32mmtt2mmmm1m0mmt1m0mtm3mmt0mt3mmm1mm03t0mmtt0m0mm0mm0mm0t2mm2mmt2tm2mm1mtmmt2ttmmm1mtmm1mmt3m2tm2mm1m0tmmt3m2m1mmt3m2m1mmm3tm0mm2t3m0mm2m1mm1tm1mm0tm3m1mmtm3m1mmtt0t120t2mm2mm12mmm02mmm01mm2mm20t2mmmtt2mmmm10tmmtmm0t2mmmtmmt2m01mmm2m1mm020t2mm2mmtm2mm10tm2mmtmmt0mm02mmmt2m1mm12mmm0t20tm1mmtmm10tmmtmm0tmmtmm2t0mtmm0mm1t0mm0mmt0mmmt12mmmt2m1mm2mm"
theorem cC110 : scC11.run [] [] tC110 nC110 = true := by decide +kernel

noncomputable def tC111 : Tr := srch% scC11 nC111 "232t32m1mmt2mm232m1mm2smmm1m0mm1m0mm32t32smmm1mm2smmm1smmm0msmmm32m1smmm0msmmm2smmm1smmm0smmmsmmm1t3m21mmm321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmm0tm20m3smmmsmmmmt2mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmmt232smmm1smmm0smmmsmmm2smmm1smmm0smmmsmmm1321m0msmmmm21smmm0msmmm1mm03m20msmmmm32smmm1mm2smmm1smmm0msmmmsmmm1tm321tm3m21mmm0mtm21m3m0msmmmm1mm21tm321m0msmmmm21smmm0msmmm1mmt0m3m21mmm03m210msmmmmm321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmmtm1m0m3m21mmmt03tm2mmmm032m10mtmm0t32m1m0mmm31m0msmmmmtm32m10mm0smmmm2mmt2mm20m20m3smmmsmmmmm32tm32mm2smmm1mmtm01m32mmmm2t2mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmm1tm21m3m0msmmmm0mtm32mm2smmm1mm2t32t3m2m1mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmm1tm21m3m0msmmmm0mtm32m1mm2smmm1m0mm2t32smmm1m0mm2smmm1smmm0msmmm32smmm1smmm0smmmsmmmsmmm1t3m21mmm321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmm0tm20m3smmmsmmmmt3m2m1mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmmsmtmmm1t321mmm21tm3m21mmm0mtm21m3m0msmmmm1mm321t21m3m0msmmmm321smmm0smmmsmmm1smmm0msmmm21smmm0smmmsmmm1smmm0smmmsmmm0tm320m1smmmsmmmm210smmmsmmm0msmmm10msmmmmt321m0msmmmm21smmm0msmmm1mm321smmm0smmmsmmm1smmm0smmmsmmm21smmm0smmmsmmm1smmm0smmmsmmm1tm21m3m0msmmmm0mtm321m0msmmmm21smmm0msmmm1mm21t321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmm321smmm0smmmsmmm1smmm0smmmsmmm21smmmsmmm1smmm0smmmsmmm0t20m31smmmm1smmmsmmmm2310smmmsmmm0smmmsmmm10smmmsmmm0smmmsmmm310smmmsmmm0msmmm10smmmsmmm0smmmsmmmt321smmm0smmmsmmm1smmm0msmmm21smmm0smmmsmmm1smmm0smmmsmmmsmmm1t3m21mmm321smmm0msmmm1mm021msmmmm2smmmsmmm0tm20m31smmmm1smmmsmmmmt21m3m0msmmmm321smmm0smmmsmmm1smmm0msmmm21smmm0smmmsmmm1smmm0smmmsmmm0tm320tm3m20msmmmmt3m20msmmmm320smmmsmmm10msmmmm20smmmsmmm01smmmm1smmmsmmm10mtm3m210msmmmmmm20tm320msmmmm20smmmsmmm10msmmmmt320msmmmm20smmmsmmm10msmmmm320smmmsmmm10smmmsmmm0smmmsmmm2smmm10smmmsmmm0smmmsmmm0mtm1320m1smmmsmmmm210smmmsmmm0msmmm10msmmmm3m20msmmmmtt2mm32m1mm1232m1mm2smmm1m0mmm0mm32t32smmm1mm2smmm1smmm0msmmm32smmm1smmm0smmmsmmmsmmm1t3m21mmm321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmm0tm20m3smmmsmmmmt2mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmm2smmm1t321m0msmmmm21smmm0msmmm1mm321smmm0smmmsmmm1smmm0smmmsmmm21smmm0smmmsmmm1smmm0smmmsmmm0t3m20msmmmm320smmmsmmm10msmmmm20smmmsmmm01smmmm1smmmsmmmt32smmm1mm2smmm1smmm0msmmm32smmm1smmm0smmmsmmmsmmm1t3m21mmm31m0310tm3mmm0t3m2mm310smmmm0smmmsmmm21m0smmmm10smmmm0smmmsmmmtm1m30smmmm2mm12mmt2mm0232m1m0mmm31mmm232m1mmm3m1mm3mtm21mmm2121m3m0mtm21m3m0msmmmmm0t32mmmm321tm3m21mmm0mtm21m3m0msmmmm1mm21tm321m0msmmmm21smmm0msmmm1mm0tm3m210msmmmmmt3m21mmm321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmmtm1m0m3m1mm1m01m30tmmmmm0t303mmm2mm3030t30mm2mm30msmmm20smmmsmmm01msmmm1smmmsmmmt1mm30smmmsmmm20smmmm10smmmsmmm0smmmsmmmt20mmm20320mm1mmm31m0smmmsmmmm10310msmmm0smmmm1mm30m1msmmmm03mmm3tm03m2m1m0smmmmm2m10tm1m30smmmmmm0tm30smmmsmmm20mmmtm3m2m1m0mm20320mmmm32m1m0mm20mtm20m3smmmsmmmmm10310tm31mmmmm2m10tm3mmmm310mmmmm3tm3m2m1mm2tm32tm32mm2smmm1mmtm1m0mm2t2mm23smmmsmmm31smmm0msmmm1smmm0smmmsmmm1tm21m3m0msmmmm0mtm32mm2smmm1mm1tm3m21mmmtm03tm03mmm2mm3m2m1mm"
theorem cC111 : scC11.run [] [] tC111 nC111 = true := by decide +kernel

noncomputable def tC112 : Tr := srch% scC11 nC112 "2t320mtmm1tmt3m21mmmm0mtm32mm21mm1mm22tt3m1m3m0m2m3m1mmmmt31t1mmm0m31mm2mtm1m0mm1t321m0m3m2mmm21m0m31m2mmmmm0t0m3m22mmmm32t1mmm1tm1m3m2mmtm0m31mm2m1m0mm2t32m1m0mm2smmm1smmm0msmmm1m3m0msmmm1t21mmm321m0msmmm1m0msmmm1m20msmmmm0tm0m32mm2smmm1smmmmt3m2m1mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmmt31m0m2m3m1mm1m0m31m0m3m2m1mm2m1m0m32m1m0msmmm2m1m0msmmmm121ttmmm0tmm3tmt21m3m0m3m2mmmmt321mmmt21mmm21m0m321mmm21smmm0msmmm1mm1mmt321m0m321mm1mm21m0msmmm0msmmm1mm21m0m321m0msmmm1m0msmmm21m0msmmm1m0msmmm1m0m321mmmmm3tmt1mmm1m0mtmt3mmm020mtmt3m20m33m2mm320msmmm10msmmmm20msmmm0m1smmmsmmmmmm32tm2t3m3m2m1mmm3tm1m0mm1tm31mm21mm1mm0mtm32m1mm2smmm1m0mm1tm21mmmtm0mtm3m2m1mmt1232m1mm12tm32m1mm2smmm1m0mmmtm0mmm0mm2312t23smmmsmmm31m0mm1smmm0msmmm32m1mm2m1m0msmmmt3m21mmm231m0msmmm1m0msmmm30msmmm1m0msmmm0tm312mmm20msmmm10msmmmmt3m2m1mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmm2t32smmm1smmm0smmmsmmm2smmm1smmm0smmmsmmm32m1m0msmmm2m1m0msmmm1t321smmm0msmmm1mm21smmm0smmmsmmm1m0msmmm321m0msmmm1m0msmmm21m0msmmm1m0msmmm0t3m20msmmmm230msmmm0msmmm30m1smmmsmmm10msmmm0msmmmt32smmm1m0mm2smmm1smmm0msmmmsmmm1321tm3m21mmm0mtm31mm21smmm0msmmm1mm1mmt21m0m3m21mmmm12320msmmmm21m0msmmmmm203m210msmmmmm321smmm0smmmsmmm1m0msmmm21smmm0smmmsmmm1smmm0msmmm0m3m21mmm03m20mtm3120msmmmmm20smmmsmmm10msmmmmm32tm32m1mm2smmm1m0mmtm1m0mm2t3m2m1mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmm1tm31mm21smmm0msmmm1mm0mtm32m1mm2smmm1m0mm31m0m31mt0mmtmmt2m1t0mmm0mt2mm32m1mm12mm0mmt1m0m3m2m1mmm2m1m0mt32t1m0m3m1m3m0msmmmm1t321m0m1mmm21m0m321m0msmmmm21m0msmmm1mm1mmm0t0m3m20m3m2smmmmmm32t3m2m1mm2m3m1mmt1mm121m3m0msmmmm0m32m1mm2smmm1m0mm2t32smmm1m0mm2smmm1smmm0msmmm31m0msmmm2m1m0msmmm1t3m21mmm321m0msmmm1mm21m0msmmm1m0msmmm0tm20m3smmmsmmmmt3m2m1mm32smmm1smmm0msmmm2smmm1smmm0smmmsmmm2t32m1m0m32m1m0msmmm2m1m0msmmm2m1m0m32m1m0msmmm2m1m0msmmmm1t21m0m321m0m3smmmsmmm31m0msmmm1m0msmmm31m20msmmm0msmmm21m0msmmm1m0msmmm31m0m21m3m0msmmmm1m0m321m0msmmm1mm1m20msmmmmm0t320m320msmmmm20msmmm10msmmmmm20m320msmmm10msmmm0msmmm20msmmm10msmmm0msmmm10m0m231smmmm1smmmsmmmmmmsmmmt32m1m0m31m0m1m3m0msmmm2m1m0m32m01smmmmsmmm2smmm1smmm0smmmsmmm2m1m0m32m1m0m32smmm1smmm0smmmsmmmsmmmsmtmmmm131tmm0ttmt3mmmmtmt3m21mmmt31m0mm21m0m21m3m0m1mmm1m0mmmt213mm0mtm21m3m0m3m21mmmm1m0mm21m0mt321tmm0m3tm21mmm2t1mm13m21mmm0m21m3m0msmmmm1mm1mm1t221m3mmmmm20tmm321tm321m0msmmmm21m0msmmm1mm0tm3m210msmmmmmt3m21mmm321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmmtm1m0m3m21mmm21t21m3m0msmmmm21m0m3smmmsmmm31m0msmmm1m0msmmm0tm320m1smmmsmmmm210msmmm0msmmm10msmmmmt321m0msmmmm21smmm0msmmm1mm321smmm0smmmsmmm1smmm0smmmsmmm2smmm1smmm0smmmsmmm1tm21m3mmm0mtm321m0msmmmm21smmm0msmmm1mm0m21mmmt21m0m3321m0m321m0msmmmm21smmm0msmmm1mm1mm21m0m213smmmsmmm03smmmsmmm3smmmsmmm31smmm0msmmm1smmm0smmmsmmm1m0m20m3msmmmm321m0m32smmm1smmm0smmmsmmmsmmm1m0m321smmm0msmmm1mm21smmm0smmmsmmm1smmm0msmmm21m0msmmm1m0m321smmm0smmmsmmm1smmm0smmmsmmm21smmm0smmmsmmm1m0smmmsmmm30m3m21mmm1m0m321m0m3m21mmmm21m0m321m0msmmmm21m0msmmmmmm1m0mtmt3mmm0t300tmmt3m2m1mmt13mmmmtm3m20mm1m00mmm20m3t2mm1mm2mm101m0m3tmmmtm1m301m0mmmm010tt3mmmmt33mmmt31mm2m3mmm0tmmm3tm03mmmm0m3t30mm2m10t0mmmm0mt1mm3m1m0mmt0m3m2m11m3mm3m2m10m0mmmm2t32m1m0m32mtmmm20m320mtm20m3smmmsmmmmm20tm3m20msmmmmt3m20msmmmm320smmmsmmm10msmmmm20smmmsmmm10smmmsmmm0msmmm10mtm3m210msmmmmmmmt320m0m230m3m2smmmm320msmmmm20smmmsmmm10msmmmmm10mm0m31m0m0mmm20m320m320smmmsmmm10smmmsmmm0msmmm20smmmsmmm10smmmsmmm0smmmsmmm10m20m31smmmm1smmmsmmmmm20m32smmm10smmmsmmm0smmmsmmmsmmm10m3210smmmsmmm0msmmm10msmmmm210smmmsmmm0smmmsmmm10smmmsmmm0msmmm0m20m3smmmsmmmm10m3m210m3m210msmmmmmmm0mmm1t310mm0mt3mm31m0mm2m1m0mm1m2m0m1m0mmt130m3mm2mm0m330m1m31mmmmmmt30t0m3mmmt3mm301mmm2m103mmmm20mm10t1m0mmm3mm0tmmmt30m30m0m3mm2m10m1m0mm0mm20m32m1mmm10m310m3mm0mm1mm0m3mmmt33mm12tm23m3m2mtm1mm3m1mmm0tm3mm3mm33tm3m12mmm2tm32tmmtm1m0mm2t2mm2m3m1mm1tm21m3m0msmmmm0mtm32mm2smmm1mm1tm3m21mmmtm03tm0mm20mtmm10tm1m3mmm0t1mm3m2m10msmmmmtm3m20mm1m0smmmm3m2m1mmp0;"
theorem cC112 : scC11.run [nC111] [] tC112 nC112 = true := by decide +kernel

noncomputable def tC113 : Tr := srch% scC11 nC113 "stttttmtm1mmt01t3mm3m2mmmtm1mm13t0mmm2tmmtmm0t0mmmtmmtt010231mm13mmmtmm3mtmmt03mmm013mmm3mmt3mm0mm01301t3mm31mmmtm3mmtmm2t01mmm10mm023mmm2mm01mtm3mmtmm013m2tmmmtm3mm13m2mmm3tm3mm2m0mm0t1301mmtmt3m2mmm201mm2t3m1mmt31mm0mmm1tmm3tmmm0mtmtmm103mm3tmt3mmm2t0mmt0mmm3m0mm0mt0tmmmt0mmm1313mmt0mm0mm212mm0mm1m0mm30mm20mm0mmt3m22m0mm01tm03mmm3m0mmm3t3mmt1mm1mm120tt2m1mmmmtmtmmt30tmmm1m0mmt0m3mmm03tmt0mmm20mtmm0tmmtmt1mmmt3mm13m2mm0mmtt130t1tm3mmm13m2mmtmmt3m2mm3m2mm20t12mm2mm12mmmt3mm32mm2tmmmt1m0mm01mm3mm0t30mm20mm0mm30m0mm20m0mm01mm1mmt3tmm2m01mm0tt3m23m2mm13mm3mmmmtt3mm3mmt3m2mmmt3m2m0mtmm33mm2m0mm01t301tmm3mmt3m2mmm2012mm3mmt32mm2mm2mmt0mt3mmm0mm30123mmmm3mm20123mmm2mm23mm3mm01mmmt013m2mmm13ttmmm2t0mmmttmmmtmm013m2mmm3m2m1mmt33m1mm021mm10mm0mmm31mm21mtmm010mm0m2mm3mmt01301tm3mmtmmt3mm3mm21tmm0mt20mm3mm23mm3mm01tmmmt3mm3mm03m2mm13tmtmm2tmmtmmtmm3tm1mm2t3mm32mm2mmt01mmt3m2mm3m2mmt01mmtt3m2mmmm01mmm0130t13mmm13mmmtm3mm201tmmtmmtm2mm01tmmtmmtmm03m2mtmm3m2m1mm3t2mm3m0mm2t1mm1mm01t1m3mm31mm21mmmt3mm12mmmt3m2mmt13mmm3m2m01mmmtt01t301t2mm3mmtmmt3mm3mm201tmmtmmt2mm2mm01tmmmtmm301tmmmt2mm3mm201tmmmt2mm2mm01mmtmmt30mtmm20mtmm01mm1mm023mmm23tmmtmm1mmt03m2tmm1mmt13m2mtmtt1mmmm0mt3mm12mm0mm3m1m0mt3m1m0m1mmt3m1mmm23tm3mmtmm01mmtmm01t2301mmt3mmm1m0mt2mmmt0mm0mm301mmtmm201mmtmm01mmmt013mmm3m12tmmmm03m2mm3m2mmt3t1mm3mm2tmm01tmmtmmtm0mm13t3mm1mm2tmmtmm0tmmt1mmmt013t01mmtmm01mmmt21m0mtmm0mm20mm0mmt103mm3m2mmm03mm3m2mmt03tmm2tmm1tmmmtmm3m2m01mmt1mm3m1mm0130tmmtmm2t0mm0mmt0mm0mmt3m2m0mm03mm13mmmt3m2m0mtmm3m2m0mmttttm01ttm13m2tm2mmm03mmmt31m0m3m2mm21m0m23tmmt1mmtmmtmtmm1m0mm231mm1mmtmmttm30mm2mmt30mtmm0m20mm1m0mt13mmmtt3mmmm0m3mmttm3m2mmt3tm1mm12tm23m1mm3m1mmm0tm03m1m0mm1mmtm3mm31t3mmmtmt0mmm2t31m0mm1tt2mmmm0mt2mm1m0mmtt1m0m3m3m2m1mmmm1t3m21mmmtt31m0mm21m0m3m1mmm1mmm0t30mm0tt1mmmm12mmt1mm0m13mmmtt0m3m12mm3m1mmt3mmmmt3m2m1mm3t3mm2m1mm12t23mtm1mm1mm32m1m0mm2t0mmm1t21mmmm0m3tm1mm2tmmtm1m0mmtm23m1mmm0t13mm0tm0mmm30mm12m0mm0t0m1mmmt1mm3m1mmt3mm2m1mmttt131mm1mm03mm23mm1m0m3ttt2m1m0mmmmm2ttt31mm2m1m0m1m3m0mt3m2m1mmmmmmt1tt30mm21m0m21m0m3mtmtmmm1mmmm0tt0m31mm2m1m0m3m2m1m3mtmmtmmm3tt3mm13mmmt1m0mtm2mmm1t2t23mtm2mm3m1mm23mt32m1mm2m1m0mmt2m3m1mmm31m0mm1tmt3m21mmmm0mtm32mm23m2m1mm1mmtm1m03mmmt22m1m0m3t3m2m1mmmt2t3m3m2m1mmm31m0mm0t13m21mmmmm32mtm1mm2tmtmmtm0mm32m1mm1m0mt32m1mm2m1m0m3tmm2m1mtmmt3m2m1mmm31m0m3m1mm1m20mt3m21mmm321m0m3mtmtmmm21m0mt21m3m0m3m21mmmmt31mm21m0m21mmmmmm0mmttmmm0tt123mmmm103tmmm3m2tmmm0tmt13mmmmtm3mmt130m3mt2m1mmm20m32m1m0mmtm0m123mtmtmmmm0mt3mm31mmm0m30mtmmt2m1mm1m0m3m1mmmtt3mm3m2m1mmt3tm3m2mm23tm123m2m1mmm0mmt2m1mm2t32mm22mm1mm323m2m1mm1m0mm232m1m0mm2t3m2m1mmm1tmm0mtm32m1mm2m1m0mm13m21mmm0m3m2m1mm13mtm21mmm0m3m2mtm1mm13mtm1m0mm030tm03m2m1mmmmtm2m103mmm0tm3mmmtm1mm3t3m12mm0tmm3mm1m0m1ttmmmtmt0mmmp0;t1m0m3mt2m1m0msmtt0mtq0;mmmmtt0mt1mmm2mmmm13m2mm03mm3mt1mmm131mm21mm1mm03mm3mm1t31mm21mm1mm301tmmmtmm201tmmmm1m0mm0t3m2mm3m2mmt3mm3m2mmtt013t12mm0mtmm1m0m3mtmm2t12t3mmmm02mm23mmm01mm32mm2tmmmt1m0mm1m0mmt013m2mmm3m2mm130mtm0mm0m2tmmm0mmt3m2m1mm23mm1mm1tt31m0mt3mmm21m0m3mm1m0mtmm313mm0mm21m0mm0mm312mm02mm3mm212mm02mm2mm1m0mm0t013m2mmm13tmm2tmmtmmtmm30mm120mtmm0mm0mmt33m2mm2tmm11mm0mm1231m0mm31m0mmmt31mm2mmtt30mmmmm00mtmtmm3mmt131tmmt0m3mm0m3mm2t1m0m23m1mmtmm1m0m20mm0mmt1m0mm1m0m3mm0t03mm3m120mmm0mm30m1mm20m2mm0m1mmt33mm2t3mm2mm1m03mmt3m2mm2m1mmt231mm2mm01m3mm3mtt2mmmm3m21mm1m00mmm131t2mmm0tmmtm3mm21tmm0tmmtmm1m0mm030mm20mm10mmm3t3mm3m2m1mm2t0mm1mmt11mm02mm3m1mm130mmm00mtmmt3mm3m1mmtt1t31tmm0tmmtmm21tmm0mt2mm2mm1m0mm31m0mtmm21m0mtmm1m0mm0t30mtmm20mm10mm0mm30mm20mm10mm0mmt3m2mt0m3mt1mm1tt2mmmm0mtm1mm1m0mt1m0m0tt3mmmmmt1m0m0mmm3tmm2m01mmtmm1t23t1m0m3mm1m0mmt1m0mm1mm1mt0mmm301mmm21m0mm1m0mm0t103mmt3mm3mmtmm3m2m1mmt3tmm2tmm1tmm0mtmm3mt2m1m0m3mm2m1m0mmt13t1m0mm1m0mm2t1m0mm1m0mmt1m0mm1m0mm0t30mm2m0mm3m2m1mmt3m2m1m0mm23mm1mm131mt0mm0mm2t0mm1mmt1mm1mm0t3m2mm03mm3mm3m2mt1mm1mmttttmtm0mmt0t20tmtmmm1mm2t0mmm10m2mmmt0mm12mm0mm0t2tmm1tmm0tm2mmm2m1mmt02m1mmm1mmtt0t20mm1mm20mm10mmm2m1mm02t0mm02mmm10tmmtmmtmmt02mmm02mmm0t20tmmm10mmtmm20mm10mmtmmt2m1mm2m0mmtt0t20mm10mmm2m10mmmt2m1mm1mm02tmm1tmmmt0mm2mmt02m1mmtmm02m1mm2mm"
theorem cC113 : scC11.run [nC112] [qC110] tC113 nC113 = true := by decide +kernel

noncomputable def tC114 : Tr := srch% scC11 nC114 "rrttttttmtm3mmtt4m2mm4m3m2m1mmt44mm232mm2mm011mm4mm3mm43m2m1mm230ttt2mmmmm4mtmtmm42m1mm2m1m0mm141m0mm231tmm0mtmtmm1mm1tmm0mtmtmm0240tmmtmtmm0m3mmm4m2m1m0mmtt1t343mtmmt4tmmmm2tmmttmmm4m2mm0ttmmmt1t4m23tmtmmmtmtmm4mm0ttmmmt4mm3m1mmttt4m0mm0mm4m2mmt1mmmt4m2m1m0mm4m2m1m0mm02t34mmm34mmm1tmmmttmmmtt34t3mm4mmt1mm1mm2tmtm2mm1tm1mmt0mm0mtmm34t3mtmm4m2mmt41mm1mm1m4mm2t2m0mm1mm1t4mm4mtmtmmt00mm4m2mm03mm3tm4mmt2mm2m1mmt4t4mm4mm23t0mm4mmt4mmm1tmm0tmmt4tmttmmm23mtmm1m0mt3mm4m2mm2m1m0mt4m3m2mmttt3m1mmmmm24t4mm3mm3t2mm2mmt2mm3mm1t3mm0mm0tmmt3mm3mmttt4t2mm4m2mm23t4mm4mmt3mm2mm1tm4mm0tmmtm4m2mm4t4m3mm4m1mm23t42mm2mm43mm2mmt2mm4m1mmt14mm04mmt4m1mm4mm14mm01mm4mmt14t0mm4m2mm23t2mm2mmt0mm2mmt4mm4mm0t4mmm4mtm0mm14t4m2mm4m2mm23t42mm1mm2mmt2mm4mmt4mm4mm0tmmt4m2mm4m2mmt4tt3mm4mm4mm23t2mm2mmttmm2mmt11mm0mt3mm4mm14mm0mt1mm4mm24t2mm4mm3t4mmmtmmt1m0mtttt3mmmmmm1m0mmttt4tmm23tmmtmm1mt0mtmm0mm4tmm23tmmtmm1m0mtmmt04tmm23tmmm1mmm4m23mm1m0mmtt4m23mm1m0mm4m2tmm1m0mmt12mm0mm02mmmtttttmmt4mm4tmtmtmmt3m02mmm0234mmtmtmm1mmmtt4tmm2t3mmmt1m0m3mmtt1m0mttt4m3m0mmmmm1mm1mm4t4mm3mm23tm42mmmtm0mmt1mm010mm0m3mmtm4m3mmt4tmm23tmmm1m0mt34mmt2mm0ttmmm4mm3m2m1m0mtt4m3mm4mmtttmmmm4t1mm4m2mm23tm4mmtm4mm1tmm0tmmtmmtt4tt3mm03mmm4m2mmt23t4mm2mmtm0mm1tmm0tmmtm4mm23t3mmmt2mm4mm1tmmt0m4m1mm0m0mm4t4mm4mmt23mm1m0mtmm23tmmm1m0mmt4t4mm4mm23t2mm4mmtm2mm1tmm0tmmtmm4t0mm4mmt23mm1m0mtmm23mm1m0mmttt4tmmt23mm1m0mm123mmm0mm24tmm3tmmm1m0mmt4m23mm1m0mm4m23mm1m0mmtt4m23mm1m0mm4m2m1m0mmt4m2m1mm4m1mmttttttmtm2mmtt2mm3m1mmt2mm02mmmtt3m1mm233m1mmtm32mmm1m0tm02mmmmtt3m1t23m1mmmm0t3mmmm3m1mm23mm1m0mmtt13ttmmt0mm3mm2t2mm1mmtm1mm0tmmtmm3t2mm2mm12ttmm3mmtmmt0mm0mmtt32mm122mmm00mmm3m12mmm3tm3mm012tmmtmmmmttt13tmm2tmmtmm0mm3tm2mm12tmmtm2mm0tmmmt3m012tmmmmm3m12tmmm0mmt1t3m2mm23mmmt0mmm23tmmm1m0mmttt3m12mmm3m12mmmt3m1mm3m1mmt1mm3m1mmrtttttmmt4mm4tmtmtmmt12mmm34mm2tmtmm0mmtt4tmm0t13m2mmm2mmt3mmttttt4m3m1mmmmmmm4t4mm3mm23tm42mmmtm1mmt01mmm14mm03mmtm4m3mmt4tmm023tmmm1mmt34mmt2mm1tmm0m4mm3m2m0mtt4m3mm4mmtttmmmm4t0mm2mm23tm4mmtm4mm01tmmmtmmtt4tt3mm3mm0tmmmt23t4mm2mmtm1mm01tmmtmmtm4mm23t3mmmt2mm4mm01tmmtmmt0mm1mm4t4mm2mmt23mm01mmtmm23tmmm01mmmt4t4mm4mm23t2mm4mmtm0mm01tmmtmmtmm4t1mm4mmt23mm01mmtmm23mm01mmmttt4tmmt23mm0mm23mm0mm4tmm23tmmm01mmmt4m23mm01mmm4m23mm0mmtt4m03m2mmm4m2m0mmt4m2m0mm4m2m0mmttttttttttt4q0;3m2q1;1m0q2;q3;4m23mm1m00m4mm4m3m1m0m3mm4m2m1m0m3m1mm4m3m1m0m3mm3m1mm3m1mmtmmtmmtt2mm4m2mm44mm23mtm2mm1mmtt4tmm23mmt1mmt1mm0mm4tmm23tmmm1m0mmt44mtmm23tmmm1m0mm4tm4mm23tmmtm4mm1m0mmttt44m2mm23tmm2mm1m0mtmmt42mm234mmm1m0m4m2mm44mm232mmm1m0m4mmt344mmtmm2m1m0mm44mm23mm01mmmt4tm2mm23tmmtmm01mmtmmt4m23mm1m0mm4m23mm1m0mmttt4m23mm1m0mm4m23mm1m0mmt4m23mm1m0mm4m2m0mmtt24mm1mm4m2m1mmt4m2m1mm4m2m1mmtttttmtt3mm3m2m0mmttt13m21mmm02mmm3m1mm2m1mm23mm1m0mmttt3mm3mm3mmt3m01mmm13mmmttt31mm121mmm0mmt33mm21mm1m0mm3m1mm02t3tmm3mm33mmtmmt1mm1mmtmmtt32mm121mm3mm02mmm13mmm3tm3mm12tmmm0mmttt3m12tmmm0mm3tmm12mm0mmt3m12mmm3m12mmmtt3m12mmm3m1mm3tmmt1mm1mmttt3m12mmm3m1mmt3m1mm3mmtt1mm3mmt3mm3mmttttmtt2m0mm21mtm0mm01tm01mmm2mm1mmt2t2mmm1t20mmm0mm0ttmmm2m0tmmm12tmmtm2mm0mtm2mmttt122mm02mmm0m1mm02tmm1mmm2t2mm1mm01t2mm20mm0mmtm2mmtmtmmt2t2mm2mm1t02mmm02mmm0t2mm0mmt0mm2mm2t2m1mmm1t02mmmtt0mmmm0t2mmmt1mmtt1mmmmttt022mm1tmmmm2tmm01tmmmmt20mm1tmm0mm2m01mmmtt2m1m0mm2m01mmm2m01mmmttt2m01mmm02mmmtt02mmmmmttmmtmm"
theorem cC114 : scC11.run [] [qC111, qC112, qC113, qC114] tC114 nC114 = true := by decide +kernel

end AK
