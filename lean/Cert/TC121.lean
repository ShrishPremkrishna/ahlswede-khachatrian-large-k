import Cert.TC120

/-! # The search tree of box C12, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC120 : Tr := tieT% scC12 5 0 "AmBAABCmEmmBCmEmmBCmCCEmmmmAAmACmmCmCCCCEmEEEEmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmmmBCEmECmABECmABECmAAmEDmDDDAmmmmmmEmAmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmEmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBDmmmmmAmACmmmBAmAmmmmmmAECBmmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC120a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC120b : Tr × Tr := (tieT% scC12 5 3 "AmCmCEmmm", tieT% scC12 5 4 "m")
noncomputable def fC120c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC120d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC120e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC120 : qC120.run scC12 [] aC120 [fC120a, fC120b, fC120c, fC120d, fC120e] = true := by decide +kernel

noncomputable def aC121 : Tr := tieT% scC12 5 0 "AmBAABCmEmmBEmCmmBCmCCEmmmmAAmACmmCmCCCCEmEEEEmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmmmBCEmECmABECmABECmAAmEDmDDDAmmmmmmEmAmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmEmmAmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBDmmmmmAmACmmmBAmAmmmmmmAECBmmCmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC121a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBEmEmmm")
noncomputable def fC121b : Tr × Tr := (tieT% scC12 5 3 "AmCmCEmmm", tieT% scC12 5 4 "m")
noncomputable def fC121c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC121d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC121e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC121 : qC121.run scC12 [] aC121 [fC121a, fC121b, fC121c, fC121d, fC121e] = true := by decide +kernel

noncomputable def aC122 : Tr := tieT% scC12 5 0 "AmBAABCmEmmBCmEmmBCmCCEmmmmAAmACmmCmCCCCEmEEEEmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmmmBCEmECmABECmABECmAAmEDmDDDAmmmmmmEmAmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmEmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBDmmmmmAmACmmmBAmAmmmmmmAEDBmmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC122a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC122b : Tr × Tr := (tieT% scC12 5 3 "AmCmCEmmm", tieT% scC12 5 4 "m")
noncomputable def fC122c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC122d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC122e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC122 : qC122.run scC12 [] aC122 [fC122a, fC122b, fC122c, fC122d, fC122e] = true := by decide +kernel

noncomputable def aC123 : Tr := tieT% scC12 5 0 "AmBAABCmEmmBEmCmmBCmCCEmmmmAAmACmmCmCCCCEmEEEEmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmmmBCEmECmABECmABECmAAmEDmDDDAmmmmmmEmAmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmEmmAmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCEmDmmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBEmmmmmACBDmmmmmAmADmmmBAmAmmmmmmAECBmmCmmCmmAEmmmmmmmBAEmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC123a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC123b : Tr × Tr := (tieT% scC12 5 3 "AmCmCEmmm", tieT% scC12 5 4 "m")
noncomputable def fC123c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC123d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC123e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC123 : qC123.run scC12 [] aC123 [fC123a, fC123b, fC123c, fC123d, fC123e] = true := by decide +kernel

noncomputable def aC124 : Tr := tieT% scC12 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmACmmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDDmmmmmDmmmmmmmBCDmDCmABDCmABDCmAAmDEmEEEAmmmmmmDmAmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCDmEmmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBDAAmAmmmAmmmmmmmmmmEADCEBADCEBDAAmCAmEBDmmmmmACBEmmmmmAmACmmmBAmAmmmmmmADCBmmmCmmADmmmmmmmBADmmmCDmEmmDAmmEmmmmmm"
noncomputable def fC124a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC124b : Tr × Tr := (tieT% scC12 5 3 "AmCmCDmmm", tieT% scC12 5 4 "m")
noncomputable def fC124c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC124d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC124e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC124 : qC124.run scC12 [] aC124 [fC124a, fC124b, fC124c, fC124d, fC124e] = true := by decide +kernel

noncomputable def aC125 : Tr := tieT% scC12 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmACmmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDDmmmmmDmmmmmmmBCDmDCmABDCmABDCmAAmDEmEEEAmmmmmmDmAmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCDmEmmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmDmmAmAmmmmmmmmmmEADCEBADCEBDAAmCAmEBDmmmmmACBEmmmmmAmACmmmBAmAmmmmmmADCBmmCmmCmmADmmmmmmmBADmmmCDmEmmDAmmEmmmmmm"
noncomputable def fC125a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC125b : Tr × Tr := (tieT% scC12 5 3 "AmCmCDmmm", tieT% scC12 5 4 "m")
noncomputable def fC125c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC125d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC125e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC125 : qC125.run scC12 [] aC125 [fC125a, fC125b, fC125c, fC125d, fC125e] = true := by decide +kernel

noncomputable def aC126 : Tr := tieT% scC12 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmAmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDEmEEEDmmmmmmmmDmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDCmEmmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCEmEEEAmmmmmmCmAmmmmmmmmDEEmACDEmBACEmDBCAAmAmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBCmmmmmADBmmmmAmAEmmmBAmAmmmmmmACDBmmmDmmACmmmmmmmBACmmmCDmAmmDEmmEmmmmmm"
noncomputable def fC126a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC126b : Tr × Tr := (tieT% scC12 5 3 "AmCmCDmmm", tieT% scC12 5 4 "m")
noncomputable def fC126c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC126d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC126e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC126 : qC126.run scC12 [] aC126 [fC126a, fC126b, fC126c, fC126d, fC126e] = true := by decide +kernel

noncomputable def aC127 : Tr := tieT% scC12 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmACmmCmCCCCDmDDDDmmmmmmmmmCmCCCCDmDDDEmEEEDmmmmmmmmDmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDCmEmmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCEmEEEAmmmmmmCmAmmmmmmmmDEEmACDEmBACEmDBCAAmAmmmAmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBCmmmmmADBEmmmmmAmAEmmmBAmAmmmmmmACDBmmDmmDmmACmmmmmmmBACmmmCDmAmmDEmmEmmmmmm"
noncomputable def fC127a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBCmCmmm")
noncomputable def fC127b : Tr × Tr := (tieT% scC12 5 3 "AmCmCDmmm", tieT% scC12 5 4 "m")
noncomputable def fC127c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC127d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC127e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC127 : qC127.run scC12 [] aC127 [fC127a, fC127b, fC127c, fC127d, fC127e] = true := by decide +kernel

noncomputable def aC128 : Tr := tieT% scC12 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmBmmCmAmmmmBmCmABAmmmBmmmm"
noncomputable def fC128a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "BmBmm")
noncomputable def fC128b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC128c : Tr × Tr := (tieT% scC12 3 5 "m", tieT% scC12 3 6 "m")
theorem rC128 : qC128.run scC12 [] aC128 [fC128a, fC128b, fC128c] = true := by decide +kernel

noncomputable def aC129 : Tr := tieT% scC12 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCACBABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAAmBmmAmmmCBAAmCmmAmmmmBACmmmACmAmBmmCmAmmAmmAmmBmCmABAmmmBmAmmmm"
noncomputable def fC129a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "BmBmm")
noncomputable def fC129b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC129c : Tr × Tr := (tieT% scC12 3 5 "m", tieT% scC12 3 6 "m")
theorem rC129 : qC129.run scC12 [] aC129 [fC129a, fC129b, fC129c] = true := by decide +kernel

noncomputable def aC1210 : Tr := tieT% scC12 5 0 "AmBAABCmEmmBEmCmmBCEmEECmCmDmmmmCCEEmEmDmDDCEmDEmmmmmmmmmAACmmADmmCmCCCCEmEEEEDmDDDDmmmmmmmmmmmmmCmCCCCEmEEEEmmmmmEmmmmmCmCCDmDDEmEEBmBmAEmmmmmmmmmCmCDmDEmEBmCmEmmmmmBCEmECmABECmABECmAAmEDmDDDAmmmmmBmmEmACmBmmmAmmEmmEmCmAmmmmEmCmBmmmCDEmEDmACEDmBACEDmBEAAmAmmmAmAmmmmmEmAmmmmmEmDmCmmmDEEmABCEmDABCEmDAAmCEmDmmDmmEmACmDmmmDAmmmDEmCAmmmmEmCmmEmCmAmmmmmEmCmDmBmmEAECDBAECDBEAAmCAmDBEmmmmmACBDmmmDmmmAmACmmmBAmAmmmmmmAECBmmCmmCmmAEmCmmmmmmmBAEmECmmmmCEmDmmEAmmDmmmmmm"
noncomputable def fC1210a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BCmCmmBCmCmmm")
noncomputable def fC1210b : Tr × Tr := (tieT% scC12 5 3 "AmCmCEmmm", tieT% scC12 5 4 "m")
noncomputable def fC1210c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1210d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1210e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1210 : qC1210.run scC12 [] aC1210 [fC1210a, fC1210b, fC1210c, fC1210d, fC1210e] = true := by decide +kernel

noncomputable def aC1211 : Tr := tieT% scC12 5 0 "AmBAABCmDmmBCmDmmBDCmCCDmDmEmEECDmEDmmmmmmmmDDCCmCmEmmmmmAACmmACmmCmCCCCDmDDDDEmEEEEmmmmmmmmmmmmmCmCCCCDmDDDDmmmmmDmmmmmCmCCDmDDBmBmEmEEADmmmmmmmmmCmCDmDBmEmECmDmmmmmBCDmDCmADCmBABDCmAAmDEmEEEAmmmmmBmmDmACmBmmmAmmDmmDmCmAmmmmDmCmBmmmCDDmEmEACDmBEABCDmEAAmCDmEmmEmmDmACmEmmmEAmmmEDmCAmmmmDmCmmDmCmAmmmmmDmCmEmBmmmDEEmACDEmBACDEmBCAAmDBmmmDmmAmAmmmmmDmAmmmmmDmEmCmmEADCEBADCEBDAAmCAmEBDmmmmmACBEmmmEmmmAmAEmmmBAmAmmmmmmADCBmmCmmEmmADmCmmmmmmmBADmDCmmmmCDmEmmDAmmEmmmmmm"
noncomputable def fC1211a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BCmCmmBCmCmmm")
noncomputable def fC1211b : Tr × Tr := (tieT% scC12 5 3 "AmCmCDmmm", tieT% scC12 5 4 "m")
noncomputable def fC1211c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1211d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1211e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1211 : qC1211.run scC12 [] aC1211 [fC1211a, fC1211b, fC1211c, fC1211d, fC1211e] = true := by decide +kernel

noncomputable def aC1212 : Tr := tieT% scC12 5 0 "AmBAABCmDmmBCmDmmBCmCCDmmmmAAmAmDmDDDDCmCCCCmmmmmmmmmCmCCCCDmDDDEmEEEDmmmmmmmmDmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDCmEmmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCEmEEEAmmmmmmCmAmmmmmmmmDEEmACDEmBACEmDBCAAmAmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBCmmmmmADBmmmmAmAmmBAmAmmmmmmACDBmmmDmmACmmmmmmmBACmmmCDmAmmDEmmmmmmm"
noncomputable def fC1212a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1212b : Tr × Tr := (tieT% scC12 5 3 "AmCmCDmmm", tieT% scC12 5 4 "m")
noncomputable def fC1212c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1212d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1212e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1212 : qC1212.run scC12 [] aC1212 [fC1212a, fC1212b, fC1212c, fC1212d, fC1212e] = true := by decide +kernel

noncomputable def aC1213 : Tr := tieT% scC12 2 0 "AmBmBABABBAAmAmmmAmAmmmBmBmmmBmAmmm"
noncomputable def fC1213a : Tr × Tr := (tieT% scC12 2 1 "m", tieT% scC12 2 2 "m")
noncomputable def fC1213b : Tr × Tr := (tieT% scC12 2 3 "m", tieT% scC12 2 4 "m")
theorem rC1213 : qC1213.run scC12 [] aC1213 [fC1213a, fC1213b] = true := by decide +kernel

noncomputable def aC1214 : Tr := tieT% scC12 3 0 "AmBmBABABBAAmAmmmAmAmmmBmBmmmBmAmmm"
noncomputable def fC1214a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "m")
noncomputable def fC1214b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC1214c : Tr × Tr := (tieT% scC12 3 5 "AmBmBABABABAq0;BmttAAmBmmBmAmmAmmmmBmAAmBmmBmAmmmBmABAmmmBmBmmmBmABAmmmBmAmmm", tieT% scC12 3 6 "m")
theorem rC1214 : qC1214.run scC12 [qC1213] aC1214 [fC1214a, fC1214b, fC1214c] = true := by decide +kernel

noncomputable def aC1215 : Tr := tieT% scC12 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAAmmAmmmCBAAmmAmmmmBmACmAmBmmCmAmmAmmAmmBmCmABAmmmCmmmm"
noncomputable def fC1215a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "BmBmm")
noncomputable def fC1215b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC1215c : Tr × Tr := (tieT% scC12 3 5 "m", tieT% scC12 3 6 "m")
theorem rC1215 : qC1215.run scC12 [] aC1215 [fC1215a, fC1215b, fC1215c] = true := by decide +kernel

noncomputable def aC1216 : Tr := tieT% scC12 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmADCEmBACEmDBCAAmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBmmmmADBmmmmAmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1216a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1216b : Tr × Tr := (tieT% scC12 5 3 "m", tieT% scC12 5 4 "m")
noncomputable def fC1216c : Tr × Tr := (tieT% scC12 5 5 "m", tieT% scC12 5 6 "m")
noncomputable def fC1216d : Tr × Tr := (tieT% scC12 5 7 "m", tieT% scC12 5 8 "m")
noncomputable def fC1216e : Tr × Tr := (tieT% scC12 5 9 "m", tieT% scC12 5 10 "m")
theorem rC1216 : qC1216.run scC12 [] aC1216 [fC1216a, fC1216b, fC1216c, fC1216d, fC1216e] = true := by decide +kernel

noncomputable def aC1217 : Tr := tieT% scC12 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmEmEADCmBEABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmACDEmBACEmDBCAAmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBmmmmADBmmmmAmAmmmmmmACDmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1217a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1217b : Tr × Tr := (tieT% scC12 5 3 "m", tieT% scC12 5 4 "m")
noncomputable def fC1217c : Tr × Tr := (tieT% scC12 5 5 "m", tieT% scC12 5 6 "m")
noncomputable def fC1217d : Tr × Tr := (tieT% scC12 5 7 "m", tieT% scC12 5 8 "m")
noncomputable def fC1217e : Tr × Tr := (tieT% scC12 5 9 "m", tieT% scC12 5 10 "m")
theorem rC1217 : qC1217.run scC12 [] aC1217 [fC1217a, fC1217b, fC1217c, fC1217d, fC1217e] = true := by decide +kernel

noncomputable def aC1218 : Tr := tieT% scC12 5 0 "AmBAABmBmBmAAmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEAEDmBCABCDmEAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmDmmmAmmmmmmmmmmEADECBADCEBDAAmCAmEBmmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1218a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1218b : Tr × Tr := (tieT% scC12 5 3 "Amm", tieT% scC12 5 4 "m")
noncomputable def fC1218c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1218d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1218e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1218 : qC1218.run scC12 [] aC1218 [fC1218a, fC1218b, fC1218c, fC1218d, fC1218e] = true := by decide +kernel

noncomputable def aC1219 : Tr := tieT% scC12 5 0 "AmBAABmBmBmAAmAmCmCCCCmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmCmmDmACmmmmmmmmmmmmDEEmACDEmBADEmCBCAAmDmmmAmmmmmmmmmmEADCEBADECBDAAmCAmEBmmmmACBmmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC1219a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1219b : Tr × Tr := (tieT% scC12 5 3 "Amm", tieT% scC12 5 4 "m")
noncomputable def fC1219c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1219d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1219e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1219 : qC1219.run scC12 [] aC1219 [fC1219a, fC1219b, fC1219c, fC1219d, fC1219e] = true := by decide +kernel

noncomputable def aC1220 : Tr := tieT% scC12 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmBmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1220a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "BmBmm")
noncomputable def fC1220b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC1220c : Tr × Tr := (tieT% scC12 3 5 "m", tieT% scC12 3 6 "m")
theorem rC1220 : qC1220.run scC12 [] aC1220 [fC1220a, fC1220b, fC1220c] = true := by decide +kernel

noncomputable def aC1221 : Tr := tieT% scC12 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1221a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "BmBmm")
noncomputable def fC1221b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC1221c : Tr × Tr := (tieT% scC12 3 5 "m", tieT% scC12 3 6 "m")
theorem rC1221 : qC1221.run scC12 [] aC1221 [fC1221a, fC1221b, fC1221c] = true := by decide +kernel

noncomputable def aC1222 : Tr := tieT% scC12 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCABABEmEECmCmECmAAmEBmmmABmmmmmmmmmmCDABCABCEmEEDmEDmDmCAAmEmmmAmmmmmmmmmmmDEEmABCDEmABCEmDAAmBCmmmABmmmmmmmmmmmEAECDBAECDBEAAmCAmDBmmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC1222a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1222b : Tr × Tr := (tieT% scC12 5 3 "Amm", tieT% scC12 5 4 "m")
noncomputable def fC1222c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1222d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1222e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1222 : qC1222.run scC12 [] aC1222 [fC1222a, fC1222b, fC1222c, fC1222d, fC1222e] = true := by decide +kernel

noncomputable def aC1223 : Tr := tieT% scC12 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmEmACmmmmmmmmmmmEAECDBAECDBEAAmCAmDBmmmmACBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC1223a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1223b : Tr × Tr := (tieT% scC12 5 3 "Amm", tieT% scC12 5 4 "m")
noncomputable def fC1223c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1223d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1223e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1223 : qC1223.run scC12 [] aC1223 [fC1223a, fC1223b, fC1223c, fC1223d, fC1223e] = true := by decide +kernel

noncomputable def aC1224 : Tr := tieT% scC12 1 0 "Amm"
noncomputable def fC1224a : Tr × Tr := (tieT% scC12 1 1 "m", tieT% scC12 1 2 "m")
theorem rC1224 : qC1224.run scC12 [] aC1224 [fC1224a] = true := by decide +kernel

noncomputable def aC1225 : Tr := tieT% scC12 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCAmmmACmmmAAmCAmmmACmAmmmCAmAmmmCBAmAmmmmBmACmAmBmmCmAmmmmBmCmACAmmmCmmmm"
noncomputable def fC1225a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "BmBmm")
noncomputable def fC1225b : Tr × Tr := (tieT% scC12 3 3 "m", tieT% scC12 3 4 "m")
noncomputable def fC1225c : Tr × Tr := (tieT% scC12 3 5 "m", tieT% scC12 3 6 "m")
theorem rC1225 : qC1225.run scC12 [] aC1225 [fC1225a, fC1225b, fC1225c] = true := by decide +kernel

noncomputable def aC1226 : Tr := tieT% scC12 2 0 "Amm"
noncomputable def fC1226a : Tr × Tr := (tieT% scC12 2 1 "m", tieT% scC12 2 2 "m")
noncomputable def fC1226b : Tr × Tr := (tieT% scC12 2 3 "m", tieT% scC12 2 4 "m")
theorem rC1226 : qC1226.run scC12 [] aC1226 [fC1226a, fC1226b] = true := by decide +kernel

noncomputable def aC1227 : Tr := tieT% scC12 5 0 "AmBAABmBmBEmEECmmmmAAmAmCmCCCCDmDDDDmmmmmmmmmCmCCCCmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmDmmCmADmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmCmmmmmmmmDEEmACDEmBACEmDBCAAmmmAmmmmmmmmmmEACDEBACDEBCAAmDAmEBmmmmADBmmmmAmAmmBAmmmmmmACEmmDmmACmmmmmmmBACmmmCDmAmmDEmmmmmmm"
noncomputable def fC1227a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "BmBmm")
noncomputable def fC1227b : Tr × Tr := (tieT% scC12 5 3 "Amm", tieT% scC12 5 4 "m")
noncomputable def fC1227c : Tr × Tr := (tieT% scC12 5 5 "Amm", tieT% scC12 5 6 "m")
noncomputable def fC1227d : Tr × Tr := (tieT% scC12 5 7 "Amm", tieT% scC12 5 8 "m")
noncomputable def fC1227e : Tr × Tr := (tieT% scC12 5 9 "Amm", tieT% scC12 5 10 "m")
theorem rC1227 : qC1227.run scC12 [] aC1227 [fC1227a, fC1227b, fC1227c, fC1227d, fC1227e] = true := by decide +kernel

noncomputable def aC1228 : Tr := tieT% scC12 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1228a : Tr × Tr := (tieT% scC12 5 1 "m", tieT% scC12 5 2 "m")
noncomputable def fC1228b : Tr × Tr := (tieT% scC12 5 3 "m", tieT% scC12 5 4 "m")
noncomputable def fC1228c : Tr × Tr := (tieT% scC12 5 5 "m", tieT% scC12 5 6 "m")
noncomputable def fC1228d : Tr × Tr := (tieT% scC12 5 7 "m", tieT% scC12 5 8 "m")
noncomputable def fC1228e : Tr × Tr := (tieT% scC12 5 9 "m", tieT% scC12 5 10 "m")
theorem rC1228 : qC1228.run scC12 [] aC1228 [fC1228a, fC1228b, fC1228c, fC1228d, fC1228e] = true := by decide +kernel

noncomputable def aC1229 : Tr := tieT% scC12 3 0 "Amm"
noncomputable def fC1229a : Tr × Tr := (tieT% scC12 3 1 "m", tieT% scC12 3 2 "m")
noncomputable def fC1229b : Tr × Tr := (tieT% scC12 3 3 "Amm", tieT% scC12 3 4 "m")
noncomputable def fC1229c : Tr × Tr := (tieT% scC12 3 5 "Amm", tieT% scC12 3 6 "m")
theorem rC1229 : qC1229.run scC12 [] aC1229 [fC1229a, fC1229b, fC1229c] = true := by decide +kernel

noncomputable def aC1230 : Tr := tieT% scC12 2 0 "AmBmBABABBAAmAmmmAmAmmmBmBmmmmm"
noncomputable def fC1230a : Tr × Tr := (tieT% scC12 2 1 "m", tieT% scC12 2 2 "m")
noncomputable def fC1230b : Tr × Tr := (tieT% scC12 2 3 "m", tieT% scC12 2 4 "m")
theorem rC1230 : qC1230.run scC12 [] aC1230 [fC1230a, fC1230b] = true := by decide +kernel

noncomputable def aC1231 : Tr := tieT% scC12 1 0 "Amm"
noncomputable def fC1231a : Tr × Tr := (tieT% scC12 1 1 "m", tieT% scC12 1 2 "m")
theorem rC1231 : qC1231.run scC12 [] aC1231 [fC1231a] = true := by decide +kernel

noncomputable def aC1232 : Tr := tieT% scC12 2 0 "Amm"
noncomputable def fC1232a : Tr × Tr := (tieT% scC12 2 1 "m", tieT% scC12 2 2 "m")
noncomputable def fC1232b : Tr × Tr := (tieT% scC12 2 3 "Amm", tieT% scC12 2 4 "m")
theorem rC1232 : qC1232.run scC12 [] aC1232 [fC1232a, fC1232b] = true := by decide +kernel

noncomputable def aC1233 : Tr := tieT% scC12 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1233a : Tr × Tr := (tieT% scC12 2 1 "m", tieT% scC12 2 2 "m")
noncomputable def fC1233b : Tr × Tr := (tieT% scC12 2 3 "m", tieT% scC12 2 4 "m")
theorem rC1233 : qC1233.run scC12 [] aC1233 [fC1233a, fC1233b] = true := by decide +kernel

noncomputable def aC1234 : Tr := tieT% scC12 1 0 "Amm"
noncomputable def fC1234a : Tr × Tr := (tieT% scC12 1 1 "m", tieT% scC12 1 2 "m")
theorem rC1234 : qC1234.run scC12 [] aC1234 [fC1234a] = true := by decide +kernel

noncomputable def aC1235 : Tr := tieT% scC12 1 0 "Amm"
noncomputable def fC1235a : Tr × Tr := (tieT% scC12 1 1 "m", tieT% scC12 1 2 "m")
theorem rC1235 : qC1235.run scC12 [] aC1235 [fC1235a] = true := by decide +kernel

noncomputable def aC1236 : Tr := tieT% scC12 1 0 "Amm"
noncomputable def fC1236a : Tr × Tr := (tieT% scC12 1 1 "m", tieT% scC12 1 2 "m")
theorem rC1236 : qC1236.run scC12 [] aC1236 [fC1236a] = true := by decide +kernel

noncomputable def aC1237 : Tr := tieT% scC12 1 0 "AmAAsAAtmAmAmmAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAAmmmmmm"
noncomputable def fC1237a : Tr × Tr := (tieT% scC12 1 1 "m", tieT% scC12 1 2 "m")
theorem rC1237 : qC1237.run scC12 [qC1234, qC1235, qC1236] aC1237 [fC1237a] = true := by decide +kernel

end AK
