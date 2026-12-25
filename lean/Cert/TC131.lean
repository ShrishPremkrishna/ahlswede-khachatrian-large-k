import Cert.TC130

/-! # The search tree of box C13, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC130 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmAECmBAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC130a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC130b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC130c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC130d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC130e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC130 : qC130.run scC13 [] aC130 [fC130a, fC130b, fC130c, fC130d, fC130e] = true := by decide +kernel

noncomputable def aC131 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmEmEEEEmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBEAAmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC131a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC131b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC131c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC131d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC131e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC131 : qC131.run scC13 [] aC131 [fC131a, fC131b, fC131c, fC131d, fC131e] = true := by decide +kernel

noncomputable def aC132 : Tr := tieT% scC13 5 0 "AmBmBEmEABEABEBAAmmmmmmmmmmmm"
noncomputable def fC132a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC132b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC132c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC132d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC132e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC132 : qC132.run scC13 [] aC132 [fC132a, fC132b, fC132c, fC132d, fC132e] = true := by decide +kernel

noncomputable def aC133 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmEmEEEEmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmAECDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC133a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC133b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC133c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC133d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC133e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC133 : qC133.run scC13 [] aC133 [fC133a, fC133b, fC133c, fC133d, fC133e] = true := by decide +kernel

noncomputable def aC134 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC134a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC134b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC134c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC134d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC134e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC134 : qC134.run scC13 [] aC134 [fC134a, fC134b, fC134c, fC134d, fC134e] = true := by decide +kernel

noncomputable def aC135 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC135a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "EmEmm")
noncomputable def fC135b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC135c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC135d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC135e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC135 : qC135.run scC13 [] aC135 [fC135a, fC135b, fC135c, fC135d, fC135e] = true := by decide +kernel

noncomputable def aC136 : Tr := tieT% scC13 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC136a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC136b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC136c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC136d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC136e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC136 : qC136.run scC13 [] aC136 [fC136a, fC136b, fC136c, fC136d, fC136e] = true := by decide +kernel

noncomputable def aC137 : Tr := tieT% scC13 5 0 "AmEmEBmBABEABEBAAmmmmmmmmmmmm"
noncomputable def fC137a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC137b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC137c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC137d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC137e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC137 : qC137.run scC13 [] aC137 [fC137a, fC137b, fC137c, fC137d, fC137e] = true := by decide +kernel

noncomputable def aC138 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmEmEEEEmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC138a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC138b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC138c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC138d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC138e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC138 : qC138.run scC13 [] aC138 [fC138a, fC138b, fC138c, fC138d, fC138e] = true := by decide +kernel

noncomputable def aC139 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBEAAmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmADmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC139a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC139b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC139c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC139d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC139e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC139 : qC139.run scC13 [] aC139 [fC139a, fC139b, fC139c, fC139d, fC139e] = true := by decide +kernel

noncomputable def aC1310 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEAEDmBCAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1310a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1310b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1310c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1310d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1310e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1310 : qC1310.run scC13 [] aC1310 [fC1310a, fC1310b, fC1310c, fC1310d, fC1310e] = true := by decide +kernel

noncomputable def aC1311 : Tr := tieT% scC13 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC1311a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC1311b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1311c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1311d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1311e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1311 : qC1311.run scC13 [] aC1311 [fC1311a, fC1311b, fC1311c, fC1311d, fC1311e] = true := by decide +kernel

noncomputable def aC1312 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEAEDmBCAAmEmmDmAEmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADECBDAAmEAmCmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1312a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1312b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1312c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1312d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1312e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1312 : qC1312.run scC13 [] aC1312 [fC1312a, fC1312b, fC1312c, fC1312d, fC1312e] = true := by decide +kernel

noncomputable def aC1313 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmABDCmADCmBAAmDmmDmmmmmmmmmCDDmEmEABCDmEAEDmBCAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADECBDAAmCAmEmmmAEmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1313a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1313b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1313c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1313d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1313e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1313 : qC1313.run scC13 [] aC1313 [fC1313a, fC1313b, fC1313c, fC1313d, fC1313e] = true := by decide +kernel

noncomputable def aC1314 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDAmEmmmADmmmAmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1314a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1314b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1314c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1314d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1314e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1314 : qC1314.run scC13 [] aC1314 [fC1314a, fC1314b, fC1314c, fC1314d, fC1314e] = true := by decide +kernel

noncomputable def aC1315 : Tr := tieT% scC13 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1315a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC1315b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC1315c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC1315 : qC1315.run scC13 [] aC1315 [fC1315a, fC1315b, fC1315c] = true := by decide +kernel

noncomputable def aC1316 : Tr := tieT% scC13 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1316a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "m")
noncomputable def fC1316b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC1316 : qC1316.run scC13 [] aC1316 [fC1316a, fC1316b] = true := by decide +kernel

noncomputable def aC1317 : Tr := tieT% scC13 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1317a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "m")
noncomputable def fC1317b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC1317c : Tr × Tr := (tieT% scC13 3 5 "AmBmBABABABAq0;BmttAAmBmmmmmmBmAAmBmmmmmmmm", tieT% scC13 3 6 "m")
theorem rC1317 : qC1317.run scC13 [qC1316] aC1317 [fC1317a, fC1317b, fC1317c] = true := by decide +kernel

noncomputable def aC1318 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmADEmBCABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC1318a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1318b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1318c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1318d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1318e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1318 : qC1318.run scC13 [] aC1318 [fC1318a, fC1318b, fC1318c, fC1318d, fC1318e] = true := by decide +kernel

noncomputable def aC1319 : Tr := tieT% scC13 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC1319a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC1319b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1319c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1319d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1319e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1319 : qC1319.run scC13 [] aC1319 [fC1319a, fC1319b, fC1319c, fC1319d, fC1319e] = true := by decide +kernel

noncomputable def aC1320 : Tr := tieT% scC13 5 0 "AmBmBEmEABEABEBAAmmmmmmmmmmmm"
noncomputable def fC1320a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC1320b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1320c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC1320d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC1320e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1320 : qC1320.run scC13 [] aC1320 [fC1320a, fC1320b, fC1320c, fC1320d, fC1320e] = true := by decide +kernel

noncomputable def aC1321 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmEmEEEEmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC1321a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1321b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1321c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1321d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1321e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1321 : qC1321.run scC13 [] aC1321 [fC1321a, fC1321b, fC1321c, fC1321d, fC1321e] = true := by decide +kernel

noncomputable def aC1322 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC1322a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1322b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1322c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1322d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1322e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1322 : qC1322.run scC13 [] aC1322 [fC1322a, fC1322b, fC1322c, fC1322d, fC1322e] = true := by decide +kernel

noncomputable def aC1323 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEAEDmBCAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1323a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "EmEmm")
noncomputable def fC1323b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1323c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1323d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1323e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1323 : qC1323.run scC13 [] aC1323 [fC1323a, fC1323b, fC1323c, fC1323d, fC1323e] = true := by decide +kernel

noncomputable def aC1324 : Tr := tieT% scC13 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC1324a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "m")
noncomputable def fC1324b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1324c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1324d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1324e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1324 : qC1324.run scC13 [] aC1324 [fC1324a, fC1324b, fC1324c, fC1324d, fC1324e] = true := by decide +kernel

noncomputable def aC1325 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEAEDmBCAAmEmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDAAmEAmCmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1325a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1325b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1325c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1325d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1325e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1325 : qC1325.run scC13 [] aC1325 [fC1325a, fC1325b, fC1325c, fC1325d, fC1325e] = true := by decide +kernel

noncomputable def aC1326 : Tr := tieT% scC13 5 0 "AmDCmCDmEmEACDmEACDmEAAmCmmDmACmmmmmmmmmmmDEEmADEmADEmAAmDmmDmmmmmmEBBmADEBmADEBmDEAAmBmAmmmmmmmmmmmBCCmAEDCmBADCmEBDAAmmmAmmmmmmmmmmCADCEBADCEBDAAmCAmEmmmACmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1326a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1326b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC1326c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC1326d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC1326e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC1326 : qC1326.run scC13 [] aC1326 [fC1326a, fC1326b, fC1326c, fC1326d, fC1326e] = true := by decide +kernel

noncomputable def aC1327 : Tr := tieT% scC13 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmAmCmCCCCDmDDDDmmmmmmmmmCmCCCCmDmmmmmmmBCDmDCmEmEAECmBDABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmAmmmmmmmmDEEmADCEmBACEmDBCAAmmmAmmmmmmmmmmEACDEBACEDBCAAmEAmDBmmmmADBmmmmAmAmmBAmAmmmmmmACEmmDmmACmmmmmmmBACmmmCDmAmmDEmmmmmmm"
noncomputable def fC1327a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1327b : Tr × Tr := (tieT% scC13 5 3 "AmCmCDmmm", tieT% scC13 5 4 "m")
noncomputable def fC1327c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC1327d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC1327e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC1327 : qC1327.run scC13 [] aC1327 [fC1327a, fC1327b, fC1327c, fC1327d, fC1327e] = true := by decide +kernel

noncomputable def aC1328 : Tr := tieT% scC13 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1328a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "m")
noncomputable def fC1328b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC1328 : qC1328.run scC13 [] aC1328 [fC1328a, fC1328b] = true := by decide +kernel

noncomputable def aC1329 : Tr := tieT% scC13 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1329a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "m")
noncomputable def fC1329b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC1329 : qC1329.run scC13 [] aC1329 [fC1329a, fC1329b] = true := by decide +kernel

noncomputable def aC1330 : Tr := tieT% scC13 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1330a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "m")
noncomputable def fC1330b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC1330c : Tr × Tr := (tieT% scC13 3 5 "AmBmBABABABAq0;BmttAAmBmmmmmmBmAAmBmmmmmmmm", tieT% scC13 3 6 "m")
theorem rC1330 : qC1330.run scC13 [qC1329] aC1330 [fC1330a, fC1330b, fC1330c] = true := by decide +kernel

noncomputable def aC1331 : Tr := tieT% scC13 3 0 "AmCAACmCmCmAAmCmAmmmmmCBAACBmBmBmCAAmAmmmmmmmBABCABCBAAmAmCmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmmmmmBmCmACAmmmBmmmm"
noncomputable def fC1331a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC1331b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC1331c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC1331 : qC1331.run scC13 [] aC1331 [fC1331a, fC1331b, fC1331c] = true := by decide +kernel

noncomputable def aC1332 : Tr := tieT% scC13 5 0 "AmBAABCmEmmBCmDmmBCmCCDmmmmAAmAmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDEmEEEDmmmmmmmmDmmmmmmmBCDmDCmEmEABDCmEADCmBEAAmDCmEmmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCEmEEEEmmmmmmCmAmmmmmmmmDEEmACDEmBACEmDBCAAmDmmmAmmmmmmmmmmEACDEBACEDBCAAmEAmDBCmmmmmADBmmmmAmADmmmBAmAmmmmmmACDBmmmDmmACmmmmmmmBACmmmCDmAmmDEmmEmmmmmm"
noncomputable def fC1332a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBCmCmmm")
noncomputable def fC1332b : Tr × Tr := (tieT% scC13 5 3 "AmCmCDmmm", tieT% scC13 5 4 "m")
noncomputable def fC1332c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC1332d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC1332e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC1332 : qC1332.run scC13 [] aC1332 [fC1332a, fC1332b, fC1332c, fC1332d, fC1332e] = true := by decide +kernel

noncomputable def aC1333 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEBmmmmACBmmmmAmAmmmmmmADCmmmmmmmmBADmmmDCmAmmCEmmmmmmm"
noncomputable def fC1333a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1333b : Tr × Tr := (tieT% scC13 5 3 "Amm", tieT% scC13 5 4 "m")
noncomputable def fC1333c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC1333d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC1333e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC1333 : qC1333.run scC13 [] aC1333 [fC1333a, fC1333b, fC1333c, fC1333d, fC1333e] = true := by decide +kernel

noncomputable def aC1334 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBADEmCBDAAmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEBmmmmACBmmmmAmAmmmmmmADCmmmmmmmmBADmmmCDmEmmDAmmmmmmm"
noncomputable def fC1334a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC1334b : Tr × Tr := (tieT% scC13 5 3 "Amm", tieT% scC13 5 4 "m")
noncomputable def fC1334c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC1334d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC1334e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC1334 : qC1334.run scC13 [] aC1334 [fC1334a, fC1334b, fC1334c, fC1334d, fC1334e] = true := by decide +kernel

noncomputable def aC1335 : Tr := tieT% scC13 2 0 "Amm"
noncomputable def fC1335a : Tr × Tr := (tieT% scC13 2 1 "m", tieT% scC13 2 2 "m")
noncomputable def fC1335b : Tr × Tr := (tieT% scC13 2 3 "m", tieT% scC13 2 4 "m")
theorem rC1335 : qC1335.run scC13 [] aC1335 [fC1335a, fC1335b] = true := by decide +kernel

noncomputable def aC1336 : Tr := tieT% scC13 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmBmmCmAmmAmmAmmBmCmABAmmmBmmmm"
noncomputable def fC1336a : Tr × Tr := (tieT% scC13 3 1 "m", tieT% scC13 3 2 "BmBmm")
noncomputable def fC1336b : Tr × Tr := (tieT% scC13 3 3 "m", tieT% scC13 3 4 "m")
noncomputable def fC1336c : Tr × Tr := (tieT% scC13 3 5 "m", tieT% scC13 3 6 "m")
theorem rC1336 : qC1336.run scC13 [] aC1336 [fC1336a, fC1336b, fC1336c] = true := by decide +kernel

noncomputable def aC1337 : Tr := tieT% scC13 5 0 "AmBAABCmEmmBCmEmmBCmCCEmmmmAAmAmCmCCCCEmEEEEmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmmmBCEmECmABECmABECmAAmEDmDDDDmmmmmmEmAmmmmmmmmmCDEmEDmACEDmBAEDmCBCAAmEmmEmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBmmmmAmACmmmBAmAmmmmmmAECBmmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC1337a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBCmCmmm")
noncomputable def fC1337b : Tr × Tr := (tieT% scC13 5 3 "AmCmCEmmm", tieT% scC13 5 4 "m")
noncomputable def fC1337c : Tr × Tr := (tieT% scC13 5 5 "Amm", tieT% scC13 5 6 "m")
noncomputable def fC1337d : Tr × Tr := (tieT% scC13 5 7 "Amm", tieT% scC13 5 8 "m")
noncomputable def fC1337e : Tr × Tr := (tieT% scC13 5 9 "Amm", tieT% scC13 5 10 "m")
theorem rC1337 : qC1337.run scC13 [] aC1337 [fC1337a, fC1337b, fC1337c, fC1337d, fC1337e] = true := by decide +kernel

noncomputable def aC1338 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1338a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1338 : qC1338.run scC13 [] aC1338 [fC1338a] = true := by decide +kernel

noncomputable def aC1339 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1339a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1339 : qC1339.run scC13 [] aC1339 [fC1339a] = true := by decide +kernel

noncomputable def aC1340 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1340a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1340 : qC1340.run scC13 [] aC1340 [fC1340a] = true := by decide +kernel

noncomputable def aC1341 : Tr := tieT% scC13 1 0 "AmAAsAAtmAmmAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC1341a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1341 : qC1341.run scC13 [qC1338, qC1339, qC1340] aC1341 [fC1341a] = true := by decide +kernel

noncomputable def aC1342 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1342a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1342 : qC1342.run scC13 [] aC1342 [fC1342a] = true := by decide +kernel

noncomputable def aC1343 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1343a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1343 : qC1343.run scC13 [] aC1343 [fC1343a] = true := by decide +kernel

noncomputable def aC1344 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1344a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1344 : qC1344.run scC13 [] aC1344 [fC1344a] = true := by decide +kernel

noncomputable def aC1345 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1345a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1345 : qC1345.run scC13 [] aC1345 [fC1345a] = true := by decide +kernel

noncomputable def aC1346 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1346a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1346 : qC1346.run scC13 [] aC1346 [fC1346a] = true := by decide +kernel

noncomputable def aC1347 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1347a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1347 : qC1347.run scC13 [] aC1347 [fC1347a] = true := by decide +kernel

noncomputable def aC1348 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1348a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1348 : qC1348.run scC13 [] aC1348 [fC1348a] = true := by decide +kernel

noncomputable def aC1349 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1349a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1349 : qC1349.run scC13 [] aC1349 [fC1349a] = true := by decide +kernel

noncomputable def aC1350 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1350a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1350 : qC1350.run scC13 [] aC1350 [fC1350a] = true := by decide +kernel

noncomputable def aC1351 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1351a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1351 : qC1351.run scC13 [] aC1351 [fC1351a] = true := by decide +kernel

noncomputable def aC1352 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1352a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1352 : qC1352.run scC13 [] aC1352 [fC1352a] = true := by decide +kernel

noncomputable def aC1353 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1353a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1353 : qC1353.run scC13 [] aC1353 [fC1353a] = true := by decide +kernel

noncomputable def aC1354 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1354a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1354 : qC1354.run scC13 [] aC1354 [fC1354a] = true := by decide +kernel

noncomputable def aC1355 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1355a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1355 : qC1355.run scC13 [] aC1355 [fC1355a] = true := by decide +kernel

noncomputable def aC1356 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1356a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1356 : qC1356.run scC13 [] aC1356 [fC1356a] = true := by decide +kernel

noncomputable def aC1357 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1357a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1357 : qC1357.run scC13 [] aC1357 [fC1357a] = true := by decide +kernel

noncomputable def aC1358 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1358a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1358 : qC1358.run scC13 [] aC1358 [fC1358a] = true := by decide +kernel

noncomputable def aC1359 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1359a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1359 : qC1359.run scC13 [] aC1359 [fC1359a] = true := by decide +kernel

noncomputable def aC1360 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1360a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1360 : qC1360.run scC13 [] aC1360 [fC1360a] = true := by decide +kernel

noncomputable def aC1361 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1361a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1361 : qC1361.run scC13 [] aC1361 [fC1361a] = true := by decide +kernel

noncomputable def aC1362 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1362a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1362 : qC1362.run scC13 [] aC1362 [fC1362a] = true := by decide +kernel

noncomputable def aC1363 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1363a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1363 : qC1363.run scC13 [] aC1363 [fC1363a] = true := by decide +kernel

noncomputable def aC1364 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1364a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1364 : qC1364.run scC13 [] aC1364 [fC1364a] = true := by decide +kernel

noncomputable def aC1365 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1365a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1365 : qC1365.run scC13 [] aC1365 [fC1365a] = true := by decide +kernel

noncomputable def aC1366 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1366a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1366 : qC1366.run scC13 [] aC1366 [fC1366a] = true := by decide +kernel

noncomputable def aC1367 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1367a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1367 : qC1367.run scC13 [] aC1367 [fC1367a] = true := by decide +kernel

noncomputable def aC1368 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1368a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1368 : qC1368.run scC13 [] aC1368 [fC1368a] = true := by decide +kernel

noncomputable def aC1369 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1369a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1369 : qC1369.run scC13 [] aC1369 [fC1369a] = true := by decide +kernel

noncomputable def aC1370 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1370a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1370 : qC1370.run scC13 [] aC1370 [fC1370a] = true := by decide +kernel

noncomputable def aC1371 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1371a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1371 : qC1371.run scC13 [] aC1371 [fC1371a] = true := by decide +kernel

noncomputable def aC1372 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1372a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1372 : qC1372.run scC13 [] aC1372 [fC1372a] = true := by decide +kernel

noncomputable def aC1373 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1373a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1373 : qC1373.run scC13 [] aC1373 [fC1373a] = true := by decide +kernel

noncomputable def aC1374 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1374a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1374 : qC1374.run scC13 [] aC1374 [fC1374a] = true := by decide +kernel

noncomputable def aC1375 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1375a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1375 : qC1375.run scC13 [] aC1375 [fC1375a] = true := by decide +kernel

noncomputable def aC1376 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1376a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1376 : qC1376.run scC13 [] aC1376 [fC1376a] = true := by decide +kernel

noncomputable def aC1377 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1377a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1377 : qC1377.run scC13 [] aC1377 [fC1377a] = true := by decide +kernel

noncomputable def aC1378 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1378a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1378 : qC1378.run scC13 [] aC1378 [fC1378a] = true := by decide +kernel

noncomputable def aC1379 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1379a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1379 : qC1379.run scC13 [] aC1379 [fC1379a] = true := by decide +kernel

noncomputable def aC1380 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1380a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1380 : qC1380.run scC13 [] aC1380 [fC1380a] = true := by decide +kernel

noncomputable def aC1381 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1381a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1381 : qC1381.run scC13 [] aC1381 [fC1381a] = true := by decide +kernel

noncomputable def aC1382 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1382a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1382 : qC1382.run scC13 [] aC1382 [fC1382a] = true := by decide +kernel

noncomputable def aC1383 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1383a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1383 : qC1383.run scC13 [] aC1383 [fC1383a] = true := by decide +kernel

noncomputable def aC1384 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1384a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1384 : qC1384.run scC13 [] aC1384 [fC1384a] = true := by decide +kernel

noncomputable def aC1385 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1385a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1385 : qC1385.run scC13 [] aC1385 [fC1385a] = true := by decide +kernel

noncomputable def aC1386 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1386a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1386 : qC1386.run scC13 [] aC1386 [fC1386a] = true := by decide +kernel

noncomputable def aC1387 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1387a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1387 : qC1387.run scC13 [] aC1387 [fC1387a] = true := by decide +kernel

noncomputable def aC1388 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1388a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1388 : qC1388.run scC13 [] aC1388 [fC1388a] = true := by decide +kernel

noncomputable def aC1389 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1389a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1389 : qC1389.run scC13 [] aC1389 [fC1389a] = true := by decide +kernel

noncomputable def aC1390 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1390a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1390 : qC1390.run scC13 [] aC1390 [fC1390a] = true := by decide +kernel

noncomputable def aC1391 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1391a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1391 : qC1391.run scC13 [] aC1391 [fC1391a] = true := by decide +kernel

noncomputable def aC1392 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1392a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1392 : qC1392.run scC13 [] aC1392 [fC1392a] = true := by decide +kernel

noncomputable def aC1393 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1393a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1393 : qC1393.run scC13 [] aC1393 [fC1393a] = true := by decide +kernel

noncomputable def aC1394 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1394a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1394 : qC1394.run scC13 [] aC1394 [fC1394a] = true := by decide +kernel

noncomputable def aC1395 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1395a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1395 : qC1395.run scC13 [] aC1395 [fC1395a] = true := by decide +kernel

noncomputable def aC1396 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1396a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1396 : qC1396.run scC13 [] aC1396 [fC1396a] = true := by decide +kernel

noncomputable def aC1397 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1397a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1397 : qC1397.run scC13 [] aC1397 [fC1397a] = true := by decide +kernel

noncomputable def aC1398 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1398a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1398 : qC1398.run scC13 [] aC1398 [fC1398a] = true := by decide +kernel

noncomputable def aC1399 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC1399a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC1399 : qC1399.run scC13 [] aC1399 [fC1399a] = true := by decide +kernel

noncomputable def aC13100 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC13100a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC13100 : qC13100.run scC13 [] aC13100 [fC13100a] = true := by decide +kernel

noncomputable def aC13101 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC13101a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC13101 : qC13101.run scC13 [] aC13101 [fC13101a] = true := by decide +kernel

noncomputable def aC13102 : Tr := tieT% scC13 1 0 "Amm"
noncomputable def fC13102a : Tr × Tr := (tieT% scC13 1 1 "m", tieT% scC13 1 2 "m")
theorem rC13102 : qC13102.run scC13 [] aC13102 [fC13102a] = true := by decide +kernel

noncomputable def aC13103 : Tr := tieT% scC13 5 0 "AmBEmEBmAEBmAEBmAAmEmmmmmmmmBCDmDCmEmEABECmDABECmDBAAmmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACEBDACEBDCEAAmAmmmmmmmmmACmmmmmmmBmEmmmmmm"
noncomputable def fC13103a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13103b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13103c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13103d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13103e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13103 : qC13103.run scC13 [] aC13103 [fC13103a, fC13103b, fC13103c, fC13103d, fC13103e] = true := by decide +kernel

noncomputable def aC13104 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBDEmEDmABEDmABEDmAAmEmmEmmmmmmmmmDCEmECmADECmBADECmBDAAmEmmmmmmmmmmmmmCEEmABDEmCABCEmDAAmCmmEmACmmmmmmmmmmmEAEDCBAECDBEAAmCAmDmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC13104a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "BmBmm")
noncomputable def fC13104b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13104c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13104d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13104e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13104 : qC13104.run scC13 [] aC13104 [fC13104a, fC13104b, fC13104c, fC13104d, fC13104e] = true := by decide +kernel

noncomputable def aC13105 : Tr := tieT% scC13 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmEmEEEEmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC13105a : Tr × Tr := (tieT% scC13 5 1 "m", tieT% scC13 5 2 "EmEmm")
noncomputable def fC13105b : Tr × Tr := (tieT% scC13 5 3 "m", tieT% scC13 5 4 "m")
noncomputable def fC13105c : Tr × Tr := (tieT% scC13 5 5 "m", tieT% scC13 5 6 "m")
noncomputable def fC13105d : Tr × Tr := (tieT% scC13 5 7 "m", tieT% scC13 5 8 "m")
noncomputable def fC13105e : Tr × Tr := (tieT% scC13 5 9 "m", tieT% scC13 5 10 "m")
theorem rC13105 : qC13105.run scC13 [] aC13105 [fC13105a, fC13105b, fC13105c, fC13105d, fC13105e] = true := by decide +kernel

end AK
