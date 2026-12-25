import Cert.TC130

/-! # The search tree of box C13, part 2, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC13106 : Tr := tieT% scC13 5 0 "AmBEmEBmAEBmAEBmAAmmmmmmmmBCDmDCmEmEABECmDABECmDBAAmmmmmmmmmmmmmmCDDmABCDmACDmBAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACEBDACEBDCEAAmAmmmmmmmmmAEmmmmmmmEmBmmmmmm"
noncomputable def fC13106a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "DmDmm")
noncomputable def fC13106b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13106c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13106d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13106e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13106 : qC13106.run scC13 [] aC13106 [fC13106a, fC13106b, fC13106c, fC13106d, fC13106e] = true := by decide +kernel

noncomputable def aC13107 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEBmmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13107a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13107b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13107c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13107d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13107e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13107 : qC13107.run scC13 [] aC13107 [fC13107a, fC13107b, fC13107c, fC13107d, fC13107e] = true := by decide +kernel

noncomputable def aC13108 : Tr := tieT% scC13 5 0 "AmEDmDEmADEmADEmAAmDmmDmmmmmmmEBAEAEBmBmBmAAmEDmDDDDBmAmmmmmmmEmmmmmmBCDmDCmADECmBADCmEBDAAmmmAmmmmmmmmmmmCDDmABCDmEABCDmEAAmCmmDmACmmmmmmmmmmmDADCEBADCEBDAAmCAmEBmmmmACBmmmmAmAmmmmmmADCmmmmmmmmDmCmmmmmm"
noncomputable def fC13108a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13108b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13108c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13108d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13108e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13108 : qC13108.run scC13 [] aC13108 [fC13108a, fC13108b, fC13108c, fC13108d, fC13108e] = true := by decide +kernel

noncomputable def aC13109 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmACDEmBACEmDBCAAmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEmmmADmmmAmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13109a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13109b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13109c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13109d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13109e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13109 : qC13109.run scC13 [] aC13109 [fC13109a, fC13109b, fC13109c, fC13109d, fC13109e] = true := by decide +kernel

noncomputable def aC13110 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmEmEEEEmmmmmmmBCDmDCmEmEABDCmEAECmBDAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmACDEmBACEmDBCAAmmmAmmmmmmmmmmEACEDBACEDBCAAmDAmEmmmADmmmAmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13110a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13110b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13110c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13110d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13110e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13110 : qC13110.run scC13 [] aC13110 [fC13110a, fC13110b, fC13110c, fC13110d, fC13110e] = true := by decide +kernel

noncomputable def aC13111 : Tr := tieT% scC13 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC13111a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC13111b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC13111c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC13111 : qC13111.run scC13 [] aC13111 [fC13111a, fC13111b, fC13111c] = true := by decide +kernel

noncomputable def aC13112 : Tr := tieT% scC13 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC13112a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC13112b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC13112c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC13112 : qC13112.run scC13 [] aC13112 [fC13112a, fC13112b, fC13112c] = true := by decide +kernel

noncomputable def aC13113 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC13113a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC13113 : qC13113.run scC13 [] aC13113 [fC13113a] = true := by decide +kernel

noncomputable def aC13114 : Tr := tieT% scC13 5 0 "AmECmCEmACEmACEmAAmCmmCmmmmmmmEBAEAEBmBmBmAAmECmCCCCBmAmmmmmmmEmmmmmmBCCmDmDABDCmEABDCmEAAmDmmCmADmmmmmmmmmmmmCDDmACEDmBACDmEBCAAmmmmmmmmmmmmDACEDBACDEBCAAmDAmEmmmADmmmAmAmmmmmmACEmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13114a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13114b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13114c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13114d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13114e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13114 : qC13114.run scC13 [] aC13114 [fC13114a, fC13114b, fC13114c, fC13114d, fC13114e] = true := by decide +kernel

noncomputable def aC13115 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACEDBCAAmDAmEmmmADmmmAmAmmmmmmACEmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13115a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "DmDmm")
noncomputable def fC13115b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13115c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13115d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13115e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13115 : qC13115.run scC13 [] aC13115 [fC13115a, fC13115b, fC13115c, fC13115d, fC13115e] = true := by decide +kernel

noncomputable def aC13116 : Tr := tieT% scC13 5 0 "Amm"
noncomputable def fC13116a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC13116b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13116c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13116d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13116e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13116 : qC13116.run scC13 [] aC13116 [fC13116a, fC13116b, fC13116c, fC13116d, fC13116e] = true := by decide +kernel

noncomputable def aC13117 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABEDmCABCDmEAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEmmmACmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13117a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13117b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13117c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13117d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13117e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13117 : qC13117.run scC13 [] aC13117 [fC13117a, fC13117b, fC13117c, fC13117d, fC13117e] = true := by decide +kernel

noncomputable def aC13118 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmEmEEEEmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABEDmCAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBADEmCBCAAmDmmmAmmmmmmmmmmEADCEBADECBDAAmCAmEmmmACmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC13118a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13118b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13118c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13118d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13118e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13118 : qC13118.run scC13 [] aC13118 [fC13118a, fC13118b, fC13118c, fC13118d, fC13118e] = true := by decide +kernel

noncomputable def aC13119 : Tr := tieT% scC13 2 0 "AmBAABmBmBmAAmBmAmmmmmBABABBAAAmmAmAmBBmmmABABmmmAmmmAAmAmBmAmBmmAABmABmmmmmBAmAmmmBmBAAmmmAmmmBmABAmmmBmAmmm"
noncomputable def fC13119a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "BmBmm")
noncomputable def fC13119b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC13119 : qC13119.run scC13 [] aC13119 [fC13119a, fC13119b] = true := by decide +kernel

noncomputable def aC13120 : Tr := tieT% scC13 3 0 "AmBAABmBmBmAAmBmAmmmmmBABABBAAAmmAmAmBBmmmABABmmmAmmmAAmAmBmAmBmmAABmABmmmmmBAmAmmmBmBAAmmmAmmmBmABAmmmBmAmmm"
noncomputable def fC13120a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC13120b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC13120c : Tr × Tr := (tieT% scC13 3 5 "AmBAABmBmBmABmAq0;tmAtAmmmmmmmBABABABAq0;BAtABttmtmABmmmBtABmmmAmtmmmttmAmmmtmBtmBmmmAmttAmBBmmmmmttmBmAtmmmBAttmBmmtBmmmmmttAAttmBmmBmBmtmAmmBBmmmBmAmmABAmmABmtABmmmmmBmmAAmAmBmmBmmAtmmABttmBAtmAmBmmBmtmAmmmtAmtBmmmmmtBtmBmBAtmmmmmBBmABmttmmmmtmBAmBmmmBAAtmBtmABmmmAmmmmAAttmBmmBmBmtmAmmBBmmmBmAmmAmBAmmmBmABAmmmBmBmmmBmABAmmmBmAmmm", tieT% scC13 3 6 "m")
theorem rC13120 : qC13120.run scC13 [qC13119] aC13120 [fC13120a, fC13120b, fC13120c] = true := by decide +kernel

noncomputable def aC13121 : Tr := tieT% scC13 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC13121a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC13121b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC13121c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC13121 : qC13121.run scC13 [] aC13121 [fC13121a, fC13121b, fC13121c] = true := by decide +kernel

noncomputable def aC13122 : Tr := tieT% scC13 5 0 "Amm"
noncomputable def fC13122a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC13122b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13122c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13122d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13122e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13122 : qC13122.run scC13 [] aC13122 [fC13122a, fC13122b, fC13122c, fC13122d, fC13122e] = true := by decide +kernel

noncomputable def aC13123 : Tr := tieT% scC13 5 0 "AmECmCEmDmDADEmCACEmDAAmCmmEmACmmmmmmmmmmmEBAEAEBmBmBmAAmECmCCCCBmAmmmmmmmEmmmmmmBCCmABECmABECmAAmEmmEmmmmmmmmCDDmAECDmBAEDmCBCAAmEmmmAmmmmmmmmmmDAECDBAECDBEAAmCAmDmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC13123a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13123b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13123c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13123d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13123e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13123 : qC13123.run scC13 [] aC13123 [fC13123a, fC13123b, fC13123c, fC13123d, fC13123e] = true := by decide +kernel

noncomputable def aC13124 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACmmmAmAmmmmmmAECmmmmmmmmBmABEmmmABmmmmmmm"
noncomputable def fC13124a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13124b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13124c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13124d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13124e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13124 : qC13124.run scC13 [] aC13124 [fC13124a, fC13124b, fC13124c, fC13124d, fC13124e] = true := by decide +kernel

noncomputable def aC13125 : Tr := tieT% scC13 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC13125a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "m")
noncomputable def fC13125b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC13125 : qC13125.run scC13 [] aC13125 [fC13125a, fC13125b] = true := by decide +kernel

noncomputable def aC13126 : Tr := tieT% scC13 2 0 "AmBmBABABBAAmAmmmAmAmmmBmBmmmmm"
noncomputable def fC13126a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "m")
noncomputable def fC13126b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC13126 : qC13126.run scC13 [] aC13126 [fC13126a, fC13126b] = true := by decide +kernel

noncomputable def aC13127 : Tr := tieT% scC13 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmAmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDEmEEEDmmmmmmmmDmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDCmEmmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCEmEEEEmmmmmmCmAmmmmmmmmDEEmACDEmBACEmDBCAAmDmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBCmmmmmADBmmmmAmADmmmBAmAmmmmmmACDBmmmDmmACmmmmmmmBACmmmABCDmmCAmmmmABmmmmmmm"
noncomputable def fC13127a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBCmCmmm")
noncomputable def fC13127b : Tr × Tr := (tieT% scC13 5 3 "AmCmCDmmm", tieT% scC13 5 4 "m")
noncomputable def fC13127c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC13127d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC13127e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC13127 : qC13127.run scC13 [] aC13127 [fC13127a, fC13127b, fC13127c, fC13127d, fC13127e] = true := by decide +kernel

noncomputable def aC13128 : Tr := tieT% scC13 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmACmmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDDmmmmmDmmmmmmmBCDmDCmABDCmABDCmAAmDEmEEEEmmmmmmDmAmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCDmEmmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmDmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEBDmmmmmACBmmmmAmACmmmBAmAmmmmmmADCBmmmCmmADmmmmmmmBADmmmCDmEmmDAmmEmmmmmm"
noncomputable def fC13128a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBCmCmmm")
noncomputable def fC13128b : Tr × Tr := (tieT% scC13 5 3 "AmDmDEmmm", tieT% scC13 5 4 "m")
noncomputable def fC13128c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC13128d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC13128e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC13128 : qC13128.run scC13 [] aC13128 [fC13128a, fC13128b, fC13128c, fC13128d, fC13128e] = true := by decide +kernel

noncomputable def aC13129 : Tr := tieT% scC13 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmAmCmCCCCDmDDDDmmmmmmmmmEmEEEEDmDDDDmmmmmDmmmmmmmBCDmDCmABDCmABDCmAAmDEmEEEEmmmmmmDmAmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCDmEmmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmDmmAmmmmmmmmmmEADECBADCEBDAAmCAmEBDmmmmmACBmmmmAmAmmBAmAmmmmmmADCBmmmCmmADmmmmmmmBADmmmCDmEmmDAmmmmmmm"
noncomputable def fC13129a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13129b : Tr × Tr := (tieT% scC13 5 3 "AmCmCDmmm", tieT% scC13 5 4 "m")
noncomputable def fC13129c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC13129d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC13129e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC13129 : qC13129.run scC13 [] aC13129 [fC13129a, fC13129b, fC13129c, fC13129d, fC13129e] = true := by decide +kernel

noncomputable def aC13130 : Tr := tieT% scC13 3 0 "AmCAACmCmCmAAmCmAmmmmmCBAACBmBmBmCAAmAmmmmmmmBABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmCmmCmAmmAmmAmmBmCmABAmmmBmmmm"
noncomputable def fC13130a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC13130b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC13130c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC13130 : qC13130.run scC13 [] aC13130 [fC13130a, fC13130b, fC13130c] = true := by decide +kernel

noncomputable def aC13131 : Tr := tieT% scC13 5 0 "AmBAABCmEmmBCmEmmBCmCCEmmmmAAmACmmCmCCCCEmEEEEmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmmmBCEmECmABECmABECmAAmEDmDDDDmmmmmmEmAmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmEmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBmmmmAmACmmmBAmAmmmmmmAECBmmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC13131a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBCmCmmm")
noncomputable def fC13131b : Tr × Tr := (tieT% scC13 5 3 "AmCmCEmmm", tieT% scC13 5 4 "m")
noncomputable def fC13131c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC13131d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC13131e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC13131 : qC13131.run scC13 [] aC13131 [fC13131a, fC13131b, fC13131c, fC13131d, fC13131e] = true := by decide +kernel

noncomputable def aC13132 : Tr := tieT% scC13 5 0 "AmBAABCmEmmBCmEmmBCmCCEmmmmAACmmACmmCmCCCCEmEEEEDmDDDDmmmmmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmCmCCDmDDEmEEBmBmAEmmmmmmmmmmBCEmECmABECmAECmBAAmEDmDDDDBmmmmmmBmmEmAmmmBAmmmEmCmAmmmmmmCDEmEDmACEDmBACEDmBEAAmCBmmmmAmAmmmmmEmAmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmDmmEmACmmmDAmmmDEmCAmmmmEmCmmEmCmAmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBDmmmDmmmAmACmmmBAmAmmmmmmAECBmmCmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC13132a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBCmCmmm")
noncomputable def fC13132b : Tr × Tr := (tieT% scC13 5 3 "AmCmCEmmm", tieT% scC13 5 4 "m")
noncomputable def fC13132c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC13132d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC13132e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC13132 : qC13132.run scC13 [] aC13132 [fC13132a, fC13132b, fC13132c, fC13132d, fC13132e] = true := by decide +kernel

noncomputable def aC13133 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC13133a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC13133 : qC13133.run scC13 [] aC13133 [fC13133a] = true := by decide +kernel

noncomputable def tC130 : Tr := srch% scC13 nC130 "rrtttttttt5m4mm5mm5mm5mmmmtt5mm05mmmt5m4m1mm5m4m3m1mmtt45mm3tm3mm2m15mmm45tt5m4mm4mmtttt5mmmmm5m4mmt52mmtm4mmtttt4m3mmmmmm131tttmmmmtmm2t4tmmmtttt5m0mmmmmmt5m4mmtt5mtt4mmmmmm0t0mmtttt2mmmmmmt5mtm2mm5m4m3m2m1mmtt25m4m3mm1m0m5m4m3m0mm5m4m3m2m1m0mttmmm5t4mm5m4m2mm4tm54mmm33m2mtmm2t5mmm1tm5mm0tm0tmm5mmtm5m4mmttt5t3m2mmm04t54m0mm4m3mmm3t2m5mmm2t50mm2m1mmmt15m2mm5m3mm1mmt35mmm55mm4m3m2m0mtm5mm515mmm24tm4mm33m0mm5mm15mm0mt0t5mmmt5m4mmm5mt1m0m5m4m3mm4mm35tt5m04mmm5m4m3mmt5m4m2mm5m4m2mm4t4m5t3mm3mmtm1mmt54m3mm3mm53mmmt3m2m1mmt3m2mm03mmm2tt2mm5m4mmt2m1mm5mm1t5m4mmt1mm5mm0ttm3mmt5mm5mmtt0mm5mm5m4mmt5t5m4m3m2mm1mm4t54m3mmtm4mmt4m3mm54mmm3t3m2mtmm1mm12tt5mm5m4mmt4mm5mmt1m5mm1m0mm0t4mmt0mmmt5m3mmt3m2mm5m1mm15tttt5m3mm5mm5mm5m4mm5m4m3mm4tt54m3mmm5mm54mmm3tt3m1mm2mm3m2mm2tt2mmm5mmtt5mmm4mm0tt0mmm0mmt3mm1mmttttttttt05tt4mm5mmm4m30mm20mtmm10m5mt4mmmtt5m0m4m3m2mm0m5m4m3mm0m5m4mmtt50mm4m3m2m1m00mt5m4mmmt5m4m0t3m2mm3mmttt5m4mmmmm5m3m0mm5m4m013mmm01mmm5m24mm01mm0mm5m4m023mm15mm0m15mmm5m4m03mmm25m4m3mm010mm0m2mm05m4mmm5m04m3m2m1mmm4m02mmm0t5m4mm5mmmt5mmmtt5m4mm05m2mmmt0254mmmmm135mmmmtt5tm5m4mm45mm13tm0mm2mtm1mmtm0mm045t5m4mmtttt5m4mmmmmm5t4mmtttt4mmmmmmt4m3mmtttt0mmmmmm30tmmm2t5m4mmtttt5m2mmmmmm11tmm5mm5m4mmtmmtt5m4m3m2m1m0m4m3mm52mm4m13m2mm0mt0mmm5t5mmm4tm3mm30mm2tmm1m0mmttt5t4mm5mm4t4mm4mm30mm2tmm1tmm0mm255m4m3mm45tm3mm3mm35m4mm5mm11m5mm0m5mm5t5m4mmt5m3mm5m4mm4t1tmmmt4mt3mmm54mmm3t0tmmmt0mm0mm2t5m4mmt5m2mm0mm1t1m5mm1m3mm0t5mmt5mm2mmt3mm5m4mmt45t5m4m3mm5m2mmt54m3mmtmm0mm3t0mm0mm2t5m4mm5m2mm1t5m4mm5m1mm0t5m4mm4mmt5m1mmt5m2mm0mm1t35t5m4mm5mm4t4m3mm5mmt0mmm2t1mmmt1mmm55m3mm44m3mm30mm20mm5mm0tt3mmmmt1mm3mmttttmt4m3mtm2mm4mt23mmm233mmm14m3mm04mmmtttt4tmm3tt2mm3mmm2t4mmm1t1m04mmmm04tmmmtmm4m3m2m1m0mm04tmm3m2mmtmm4m3m2m1mmt4m2mm14m2mmmttt4m3m2m1mm4m3m2m01mmm34t3mm3mmt4mm43m2mm01mmm2t4mm1mm1tm1mm0tm4mmtm4mmt4tt2mm4mm4m03mmm3tt3m1mm4mm4m3mm2tt4mmm4m3mm1tt4mmm4mm0tt4mmm0mmt4mmm4t4m3m2mm4m3m2mm3t3m4mm43m2mm3m2mm12t4m3mm341mmmmt4m0mm14mm4mm0t4mm4mmt4mm4m3mmtttt234t3mmmt3m2mmmt4mmm1t1m0mmm0t4mmmtmm44mm3m12mm0mm40tm4mmm3t4mm4mm2tm2mm11mm0mtmmt4t4m3mm2mm33mtmm2t4mm3mm1tmm0tmm4mm04t3mm4mm33m4mm2tm4mm14mmtmmtmmtt4t4m3mmt4m3mmm33m2mm22m1mm1tmm04mm4mm40mm233mmm1m0mm14t4m3mm3mm3t2mmm2t4mm4mmtmm0tmmtmmttttmt4m3m2mm4m3tm14m3mmm2m1tm1m4mm0tm0m4mmtm04mmmtt4t04m1mmm4m0mm3t42mm3tm3m2mm2m1m0tm3mmm43m2m1m0mtmtmm2m1m0mt3m2mmttt3m2mm3mmmm2t2m1mm341mm2m0mtmtmm1mm1t4m31mm2mm41m0mm1m30m31mtmtmmm20mm0m1mtmtmm0t40mm3m2mm40m1tmtmmm30mt43mmmttt43mmmmmm20m2mtmtmm10m14mmmmt4m3m2mm4m33m2mm2m10tm4mmm00m2mm0tm4m3mmm4tt0mm4m0mm0mm3tt43mmmmm2tt2mmmm1tt4mmmm0tt4mmmmt4t0mmm3t43m0mm2m1m0m0tmmmm2t4m32m1mmmm1t4m1m0m3mmm0t40mm0m33mm2mmmt4m03m2m1mmm1t4m34m3m2mm2mmt4mtmmm0t4mmmtm4m3m1mmt4m3m2mt1m0m4m3m0m4m0mm0mtt4m3mmmmt0mm4m3mmtt3m02mmtt0mmmm04m3m2mmm4tmm3m02m1mmmtt4tmm3t4m0mm4mmt12mm0mtmm22mm1m0mm0t44mm32mm124mmmm40mm32mm24mm11mmmtm4mm04tt4m3mm1tmmmtt4m0mm4mm4mmt3t3m2mm4t3mm3m2mm3mm20t2mmtmmtmm1t4m3mm0tmmmt0mm0m4mmt3t3m42mm2mm0mm2t2m4m3mm4mm1t4m3m2mmmt14mmm0mm32mm2m1mmtt4mmt2mm4m1mmt4tm0mm3m12mm0mm4t4mmm3tmm2tmm1m00mtmmttmmmtttt44m3mm343mmm24mm11mm0m4m3m2m1m0mt4mm4m3m2mm404mmm2343mm2mm2mm011mm2mmt4m0mm3mm241tmmm33m2mtmm2m1mtmm1t3mm4m1mm0t4mm1mmtm4mm4t0t3mm4mmmt4m3mm1mm3t43mtmmtm3mm3m40mmtmm2t2m1mm42mm2m1mm1tt1mm4mm4mtm3mm0t4mtmm3mmt4m3mmt4m3mm1mmt4tt04mmm3mm4m03mmm1t3t3m0mm3m4mm2t0mm0mmt1m0mm4mm342mm3mm234mmm1m3mm0tt2mm0mm0m4mmtt0mm3mm0t3mm4mmmt404mmm304mmm124m0mm1m0mm04mmt4m3m2mm0mm404mmm343mm3mm124mm1mm04mmt4mmmttttttttt03m2tt2mmm2mm13tmmm3mt2m1mmmtt3m23mt2mmm1tmm0mtt3m2m1mm3m2mm2mm3m2m1m0m3mm3m2m0mm3m232mmm13mm03mmt3m2m1mm3m2mm03m2m1m0mm3m1mm3m12mm0mm3m2mm3mmtm3m2mmtt3m2mm3m12mmm3tmtmm2t1mmt2m13mmmmt1m00m3mmmt131mmm00m1mm03mmm1m0mmtt3tmm2t2mm1mm12mm00mm3mm3ttmmm2t03mmm2mm1t3mmm0t0mmmt3mmm3tt3mmmt3mm1mmt12t2mm2mmtm3mm00m3mmtm3mm2t2m1mm2mm1t3mm3mm0t0m3mm3mmt3m2mmmttt3tt3mmmm2t2m1mm2m1mm01t3mm3mm0tmm3mmtmm3t3mmm2tt2m1mm2mm2mmt13mm03mtmmtmm1m0mm3ttm0mmtmm2t02mmm1mm1t3mmt2mmm0t0mm3mmtmtmmt3t3mmt0mmm2t2mmt2mmm1t3mmtmm0t0mm0mmtmm3t1mm3mm2tmm1tmm0tmmm"
theorem cC130 : scC13.run [] [] tC130 nC130 = true := by decide +kernel

noncomputable def tC131 : Tr := srch% scC13 nC131 "rp0;rttttmt4m3m2mm4m3tm03mmm2m01tm0mmmtm1mmtt4t1mm4m1mm3t42mm3tm3m2mm2m0mm43m2m0mtmtmm3m2m0mt3m2mmttt3m2mm0mmmm2t2m034mmmm342m0mm2m1m0mtmtmm0mm01t4m30mm2mm40mm0m331mmm2m0mmt0m4mm30mm2mmt4m3m2mm4m303mmm2m11mm0m1mm4tt1mm4m1mm1mm3tt43mmmmm0t12t2mmmt4mmmtmm2mmt4t1mmm3t43m1mm3m2m0m1mmm2t2m0mmm0t14m0m3mm4mmtmmt4m13mmm4m3t4m3m0mmm2m1tmm0mtm4m3m0mmt4m3m2mt0m4m3m1m0m4m1mm1m0mtt0mmmmt1mm4m3mmtt4m13mm0mtt1mmmm14m3mm0mm4tmm3m12mm0mmtt4tmm03t4m1mm4mm2tm2mm1tmmmttmmm14t4mm1mm3t2mm2mm2t4mm4mmtm0mm0tmmtm4mm1t24t4m3mm4m3m2m0mm3t3m2mm4t3mm3m2mm3mm1tmmtm0mmt4m3mm4m1mmt4t4m1mm4mm3t3m42mm2mm1mm2t2m4m3mm4mmt4m3m2mmm401mmm232mmmmt0t4mm2mmt4mmt4mm4m0mm0tt2mmmmt4tm1mm3m2m1m0mm4t4mmm3tmm2tmm01mtmtmmttmmmtttt44m0mm0343mmm24mm10mmm0tmmt4mm4m3m2mm41mm2343mm0mm0mm10mm0mt4m1mm2mm44m3m0mm32mtmm22m0mm01t3mm4m0mm0mtmmtm2mm4t14mmmt3mm4m3mm3t43mtmmtm3mm3m41mmtmm2t0tmmm42mm2m0mm0t1t0mm4mm0m4mm13tmmmt3mm4mmt4m3mmt4m3mm4m3mmt1t4t1mm01mmm3t3m1mm0mm2t1mm1mmt0mm3mm44m1mm342mm3mm234mmm0mm0tt4m3mm1mm4mmtt1mm3mm1tmmmt41mm31mm24m1mm010mm4mmt4m3m2mm1mm41mm343mm3mm24mm010mmmt4mmmttttt4mmmm4mtm3mmt3t4tmt4mmt4mmmtm43mmmt41mmmmt22tmmm0tm1mmm2tmmt1m0m4m3m2mmt1m0m4m3m2m1mm0mm4tt4mm1tmmmtt4m1mmmmt3tm4mm12t0mm1mmm0tm4mmtmm2t3t4mmmt2mmm3mm1tt4mmmm0tt0m4mmmmt4tmm2m1mm24tmm3mm1m0mmtt4tt4mm4mmt4m3mm4m3mmt3tm4mm24m1mm1tmm0mt4m2m1m0mtmmt1mmm3t4mm3m2mm22m4mm1tm4mm0tm1mmtm4mm4tt1mm3mmt4m1mm4mm3tt4mm43mmmt43mmmmt12t4mm4mmtmm0tmmt4mm4mm124m3mmt4mmm0tmmt3mm1mmt4tt2mmm4mm3ttmmm0t2t4mmm1tmmm2m1mmtt1mmm4mm4t1mm4mm3t4mm3mmt24mm1m0mtmm24mm1m0mmttttmt0tm3mmm3m2mmtt3m1mm03tm3mm2m1mmm0t303m2mmm23t0mm02mmmtm2mm11mmtm3mmt33mm22m013mmm3mm11m3mm3m2mm33mm2mmtmt02mmmmtt23t3mm3mtmmtm2mm1tmm0tm3mmmt303mmm22m1mm13mm02mmm33m2mm2t2mm2mm11mm03mmmt3t3m2mm3m2mm2t2mm2mm1t21mmm3mmt03mmm0mmt0303mmm223mm1mm12mm3m0mmm33mm2m1m0mmttt3t0mm3mm22mm1tmm0tmmm3t3mm2mm2t2mm2mm1t1mmm0tmmmt3t3mm3mm22m1mm1tmm0tmmm3t3mmm2t3mmm1t1mmm0tmmtmmt3t0mmt0mmm2t3mmtmm1tmm0tmmtmm3t3mmm2tmm1tmm0tmmmrtttttttt3m2m1mm3m2mm3m2mm3mm3mm3mtmmt3tmtm03mmm2tm0mm1tm0mm0mm30tttttt30mmmmmmmmmttm3m2mmtt0mmmm2t0t3tmmmmt23mmm23mmmtttt0m2m1mmm0mm0mmm10ttmmmt1mmtt1mmmm0m30mmmtt230t0mmtt3mmmmttm3mmt3m2mm0mmt03mmm0t3mmmm01tmmm1tm1mmtmm3t01mm0mm03m2mm3mm2t0m12mmm03mm3mm1t0mm0mm0mtmmt3t0t3m0mmm3m2mm03mm0t3mmm2mm120t32mmm2mmt32mm2mm23mm1mm0ttmmmt1mm1mm0tmm3mm3t01mmt3m2m1mm2mm0t3mmm3m2mm12t02mm23mm1mm03mm32mm1mm0tmtmmt1t3mmmm1mm0mt3mm3mmttt30tmmt3m2mm3m2m1mm203mmt23mm1mm23mm1mm10m1tmmtmm0m3mtmm30tmmt0m2mm3mm20tmmt3mmm10tmmt1mmm0mtmmt30tmm3m2mm203mmt2mm3mm10m1mm0m13mmm30mt1mm3mm20mtmm10m1mm0m2mmtt30m3mm20m2mm10m1mm0m3mm130m3mm20mm0mm0mm3t0mt3mmm0m3mm2t0mm0mm1t0mm0mmt0mm0mmtttttmtmmtt3mm3m2mmt2mm13mmmtt3tm0mm2m1mm130mtmm20mtm2mm0mm0tmmm0ttt3m2tmm1tmmm3m2mm3m2mm13m2mmm3tt0mm3mmtt3mm3mmm2tt3mm123m0tmmm3m0mmmtttt23m0mm13mmmmmmm1t3tm1mmmttt3mmmmmttm2mmtttt3m2mmmmmmtt130t3mmtt3mmmmt3mm3m2mm2t0mm0ttmmm32mmmt0mm0t3mmmm0tmttmmmtm3mmt30m3m2m1mm203mm312mmm20mm1mm10m3m2mm0m0mm30tmm3m2mm202mm23mm3mm103mm3mm03mm3m2mmt30ttmmmt3mm3m2mm20ttmmmt23mm1mm23m0mm1mm10tttmmmmt3mm3mm0tttmmmmt13mmm3mmt30mt3m2mmm20mtt2m1mmmm10mt1mmm0mttmmm30tmm1mm120m3mm0mm0mmttt30tmmt3mm3m1mm20tmmt2mm2mm10tmmtm2mm0tmmtm3mm30t3mmm3mtm2mm120tmmt2mm3mm0tmmtmm0tmmtm3mmt30mt3mm3mm20mt3mm12mmm10mt3mm2mm0m3m2mm30mtmm120mtmm0mm0m1mmt3t0mt3mm1mm0m3mm2t0m3mm0mmt10m3mm0mm10mm0mm3t0mtmm0mm2t0mm0mm1t0mm0mmt0mmmtttttm2tmtm2mmmtt02t2tm2tm2mmmmt0222ttm2mmtt2mmmm1mm1mmmmmmm2mm2mmtt2m1tmm0mm2tmm1mmt02t2mm2m0mm1mmm2ttt2mmmmm1tmm0tmmmtt2t0mm0mm1tmmt0mm00mmm02tmm1tmmtmmmt02tmm1t2mmmtmmtmm02m1tmmmmttt2m1m0mm2m1m0mmt2m1mm2m1mmt2m1m0mm2m1mm"
theorem cC131 : scC13.run [nC130] [] tC131 nC131 = true := by decide +kernel

end AK
