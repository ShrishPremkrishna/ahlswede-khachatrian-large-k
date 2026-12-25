import Cert.TC210

/-! # The search tree of box C21, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC210 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC210a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC210b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC210c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC210d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC210e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC210 : qC210.run scC21 [] aC210 [fC210a, fC210b, fC210c, fC210d, fC210e] = true := by decide +kernel

noncomputable def aC211 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC211a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC211b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC211c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC211d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC211e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC211 : qC211.run scC21 [] aC211 [fC211a, fC211b, fC211c, fC211d, fC211e] = true := by decide +kernel

noncomputable def aC212 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC212a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC212b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC212c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC212d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC212e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC212 : qC212.run scC21 [] aC212 [fC212a, fC212b, fC212c, fC212d, fC212e] = true := by decide +kernel

noncomputable def aC213 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC213a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC213b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC213c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC213d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC213e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC213 : qC213.run scC21 [] aC213 [fC213a, fC213b, fC213c, fC213d, fC213e] = true := by decide +kernel

noncomputable def aC214 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC214a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC214b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC214c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC214d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC214e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC214 : qC214.run scC21 [] aC214 [fC214a, fC214b, fC214c, fC214d, fC214e] = true := by decide +kernel

noncomputable def aC215 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC215a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC215b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC215c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC215d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC215e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC215 : qC215.run scC21 [] aC215 [fC215a, fC215b, fC215c, fC215d, fC215e] = true := by decide +kernel

noncomputable def aC216 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC216a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC216b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC216c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC216d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC216e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC216 : qC216.run scC21 [] aC216 [fC216a, fC216b, fC216c, fC216d, fC216e] = true := by decide +kernel

noncomputable def aC217 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC217a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC217b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC217c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC217d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC217e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC217 : qC217.run scC21 [] aC217 [fC217a, fC217b, fC217c, fC217d, fC217e] = true := by decide +kernel

noncomputable def aC218 : Tr := tieT% scC21 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC218a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "m")
noncomputable def fC218b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC218 : qC218.run scC21 [] aC218 [fC218a, fC218b] = true := by decide +kernel

noncomputable def aC219 : Tr := tieT% scC21 3 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC219a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "m")
noncomputable def fC219b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC219c : Tr × Tr := (tieT% scC21 3 5 "AmBmBABABABAq0;Bmttmmmmmmmmmm", tieT% scC21 3 6 "m")
theorem rC219 : qC219.run scC21 [qC218] aC219 [fC219a, fC219b, fC219c] = true := by decide +kernel

noncomputable def aC2110 : Tr := tieT% scC21 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCACBABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC2110a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "BmBmm")
noncomputable def fC2110b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2110c : Tr × Tr := (tieT% scC21 3 5 "m", tieT% scC21 3 6 "m")
theorem rC2110 : qC2110.run scC21 [] aC2110 [fC2110a, fC2110b, fC2110c] = true := by decide +kernel

noncomputable def aC2111 : Tr := tieT% scC21 1 0 "AmAAAAmAmAmAmAmAmAsmtt0mttmmmmmmmmmm"
noncomputable def fC2111a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2111 : qC2111.run scC21 [] aC2111 [fC2111a] = true := by decide +kernel

noncomputable def aC2112 : Tr := tieT% scC21 2 0 "Amm"
noncomputable def fC2112a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "m")
noncomputable def fC2112b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC2112 : qC2112.run scC21 [] aC2112 [fC2112a, fC2112b] = true := by decide +kernel

noncomputable def aC2113 : Tr := tieT% scC21 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC2113a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "m")
noncomputable def fC2113b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC2113 : qC2113.run scC21 [] aC2113 [fC2113a, fC2113b] = true := by decide +kernel

noncomputable def aC2114 : Tr := tieT% scC21 3 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC2114a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "m")
noncomputable def fC2114b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2114c : Tr × Tr := (tieT% scC21 3 5 "AmBmBABABABAq0;Bmttmmmmmmmmmm", tieT% scC21 3 6 "m")
theorem rC2114 : qC2114.run scC21 [qC2113] aC2114 [fC2114a, fC2114b, fC2114c] = true := by decide +kernel

noncomputable def aC2115 : Tr := tieT% scC21 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCACBABCAAmBCAmmmCmmACmBmmmCAmmmCBAmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC2115a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "BmBmm")
noncomputable def fC2115b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2115c : Tr × Tr := (tieT% scC21 3 5 "m", tieT% scC21 3 6 "m")
theorem rC2115 : qC2115.run scC21 [] aC2115 [fC2115a, fC2115b, fC2115c] = true := by decide +kernel

noncomputable def aC2116 : Tr := tieT% scC21 2 0 "Amm"
noncomputable def fC2116a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "m")
noncomputable def fC2116b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC2116 : qC2116.run scC21 [] aC2116 [fC2116a, fC2116b] = true := by decide +kernel

noncomputable def aC2117 : Tr := tieT% scC21 3 0 "AmCAACmCmCmAAmmmmmCBAACBmBmBmCAAmmmmmmmBABCABCAAmBCAmmmCmmACmBmmmCAmmmCBAmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC2117a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "BmBmm")
noncomputable def fC2117b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2117c : Tr × Tr := (tieT% scC21 3 5 "m", tieT% scC21 3 6 "m")
theorem rC2117 : qC2117.run scC21 [] aC2117 [fC2117a, fC2117b, fC2117c] = true := by decide +kernel

noncomputable def aC2118 : Tr := tieT% scC21 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC2118a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "BmBmm")
noncomputable def fC2118b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2118c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2118d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2118e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2118 : qC2118.run scC21 [] aC2118 [fC2118a, fC2118b, fC2118c, fC2118d, fC2118e] = true := by decide +kernel

noncomputable def aC2119 : Tr := tieT% scC21 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmAABDCmBDCmAAmmmmmmmmmmCDDmEmEAABECDmBCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBAAmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2119a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "BmBmm")
noncomputable def fC2119b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2119c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2119d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2119e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2119 : qC2119.run scC21 [] aC2119 [fC2119a, fC2119b, fC2119c, fC2119d, fC2119e] = true := by decide +kernel

noncomputable def aC2120 : Tr := tieT% scC21 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmAABDCmBDCmAAmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBAAmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2120a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "BmBmm")
noncomputable def fC2120b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2120c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2120d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2120e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2120 : qC2120.run scC21 [] aC2120 [fC2120a, fC2120b, fC2120c, fC2120d, fC2120e] = true := by decide +kernel

noncomputable def aC2121 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2121a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2121b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2121c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2121d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2121e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2121 : qC2121.run scC21 [] aC2121 [fC2121a, fC2121b, fC2121c, fC2121d, fC2121e] = true := by decide +kernel

noncomputable def aC2122 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2122a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2122b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2122c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2122d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2122e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2122 : qC2122.run scC21 [] aC2122 [fC2122a, fC2122b, fC2122c, fC2122d, fC2122e] = true := by decide +kernel

noncomputable def aC2123 : Tr := tieT% scC21 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEAABDECmBDCmEAAmmmmmmmmmmmmmCDDmAABCDmBCDmAAmmmmmmmmmDEEmACEmDBACEmDBAAmmmmmmmmmmmEACEDBACDEBCAAmDEmmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC2123a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "BmBmm")
noncomputable def fC2123b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2123c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2123d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2123e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2123 : qC2123.run scC21 [] aC2123 [fC2123a, fC2123b, fC2123c, fC2123d, fC2123e] = true := by decide +kernel

noncomputable def aC2124 : Tr := tieT% scC21 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmAABDCmBDCmAAmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBAAmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2124a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "BmBmm")
noncomputable def fC2124b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2124c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2124d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2124e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2124 : qC2124.run scC21 [] aC2124 [fC2124a, fC2124b, fC2124c, fC2124d, fC2124e] = true := by decide +kernel

noncomputable def aC2125 : Tr := tieT% scC21 5 0 "AmBmBCmCEmEDmDAECDBAEDCBEAAmDmmmmmmmmmmmmmmmmmm"
noncomputable def fC2125a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2125b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2125c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2125d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2125e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2125 : qC2125.run scC21 [] aC2125 [fC2125a, fC2125b, fC2125c, fC2125d, fC2125e] = true := by decide +kernel

noncomputable def aC2126 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2126a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2126b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2126c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2126d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2126e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2126 : qC2126.run scC21 [] aC2126 [fC2126a, fC2126b, fC2126c, fC2126d, fC2126e] = true := by decide +kernel

noncomputable def aC2127 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2127a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2127 : qC2127.run scC21 [] aC2127 [fC2127a] = true := by decide +kernel

noncomputable def aC2128 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2128a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2128 : qC2128.run scC21 [] aC2128 [fC2128a] = true := by decide +kernel

noncomputable def aC2129 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2129a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2129 : qC2129.run scC21 [] aC2129 [fC2129a] = true := by decide +kernel

noncomputable def aC2130 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2130a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2130 : qC2130.run scC21 [] aC2130 [fC2130a] = true := by decide +kernel

noncomputable def aC2131 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2131a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2131 : qC2131.run scC21 [] aC2131 [fC2131a] = true := by decide +kernel

noncomputable def aC2132 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2132a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2132 : qC2132.run scC21 [] aC2132 [fC2132a] = true := by decide +kernel

noncomputable def aC2133 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2133a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2133 : qC2133.run scC21 [] aC2133 [fC2133a] = true := by decide +kernel

noncomputable def aC2134 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2134a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2134 : qC2134.run scC21 [] aC2134 [fC2134a] = true := by decide +kernel

noncomputable def aC2135 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2135a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2135 : qC2135.run scC21 [] aC2135 [fC2135a] = true := by decide +kernel

noncomputable def aC2136 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2136a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2136 : qC2136.run scC21 [] aC2136 [fC2136a] = true := by decide +kernel

noncomputable def aC2137 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2137a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2137 : qC2137.run scC21 [] aC2137 [fC2137a] = true := by decide +kernel

noncomputable def aC2138 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2138a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2138 : qC2138.run scC21 [] aC2138 [fC2138a] = true := by decide +kernel

noncomputable def aC2139 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2139a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2139 : qC2139.run scC21 [] aC2139 [fC2139a] = true := by decide +kernel

noncomputable def aC2140 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2140a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2140 : qC2140.run scC21 [] aC2140 [fC2140a] = true := by decide +kernel

noncomputable def aC2141 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2141a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2141 : qC2141.run scC21 [] aC2141 [fC2141a] = true := by decide +kernel

noncomputable def aC2142 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2142a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2142 : qC2142.run scC21 [] aC2142 [fC2142a] = true := by decide +kernel

noncomputable def aC2143 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2143a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2143 : qC2143.run scC21 [] aC2143 [fC2143a] = true := by decide +kernel

noncomputable def aC2144 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2144a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2144 : qC2144.run scC21 [] aC2144 [fC2144a] = true := by decide +kernel

noncomputable def aC2145 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2145a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2145 : qC2145.run scC21 [] aC2145 [fC2145a] = true := by decide +kernel

noncomputable def aC2146 : Tr := tieT% scC21 1 0 "Amm"
noncomputable def fC2146a : Tr × Tr := (tieT% scC21 1 1 "m", tieT% scC21 1 2 "m")
theorem rC2146 : qC2146.run scC21 [] aC2146 [fC2146a] = true := by decide +kernel

noncomputable def aC2147 : Tr := tieT% scC21 2 0 "AmBmBABABAAmmmmmmmm"
noncomputable def fC2147a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "m")
noncomputable def fC2147b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC2147 : qC2147.run scC21 [] aC2147 [fC2147a, fC2147b] = true := by decide +kernel

noncomputable def aC2148 : Tr := tieT% scC21 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmAmmmm"
noncomputable def fC2148a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "BmBmm")
noncomputable def fC2148b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2148c : Tr × Tr := (tieT% scC21 3 5 "m", tieT% scC21 3 6 "m")
theorem rC2148 : qC2148.run scC21 [] aC2148 [fC2148a, fC2148b, fC2148c] = true := by decide +kernel

noncomputable def aC2149 : Tr := tieT% scC21 2 0 "AmBmBABABAAmmmmmmmm"
noncomputable def fC2149a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "m")
noncomputable def fC2149b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC2149 : qC2149.run scC21 [] aC2149 [fC2149a, fC2149b] = true := by decide +kernel

noncomputable def aC2150 : Tr := tieT% scC21 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmCmAmmAmmAmmBmCmBAAmmmAmmmm"
noncomputable def fC2150a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "CmCmm")
noncomputable def fC2150b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2150c : Tr × Tr := (tieT% scC21 3 5 "m", tieT% scC21 3 6 "m")
theorem rC2150 : qC2150.run scC21 [] aC2150 [fC2150a, fC2150b, fC2150c] = true := by decide +kernel

noncomputable def aC2151 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2151a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2151b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2151c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2151d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2151e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2151 : qC2151.run scC21 [] aC2151 [fC2151a, fC2151b, fC2151c, fC2151d, fC2151e] = true := by decide +kernel

noncomputable def aC2152 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2152a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2152b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2152c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2152d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2152e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2152 : qC2152.run scC21 [] aC2152 [fC2152a, fC2152b, fC2152c, fC2152d, fC2152e] = true := by decide +kernel

noncomputable def aC2153 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2153a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2153b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2153c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2153d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2153e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2153 : qC2153.run scC21 [] aC2153 [fC2153a, fC2153b, fC2153c, fC2153d, fC2153e] = true := by decide +kernel

noncomputable def aC2154 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2154a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2154b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2154c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2154d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2154e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2154 : qC2154.run scC21 [] aC2154 [fC2154a, fC2154b, fC2154c, fC2154d, fC2154e] = true := by decide +kernel

noncomputable def aC2155 : Tr := tieT% scC21 2 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmAmmmBmBAAmmmmm"
noncomputable def fC2155a : Tr × Tr := (tieT% scC21 2 1 "m", tieT% scC21 2 2 "BmBmm")
noncomputable def fC2155b : Tr × Tr := (tieT% scC21 2 3 "m", tieT% scC21 2 4 "m")
theorem rC2155 : qC2155.run scC21 [] aC2155 [fC2155a, fC2155b] = true := by decide +kernel

noncomputable def aC2156 : Tr := tieT% scC21 3 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmAmmmBmBAAmmmmm"
noncomputable def fC2156a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "BmBmm")
noncomputable def fC2156b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2156c : Tr × Tr := (tieT% scC21 3 5 "AmBAABmBmBmABmAq0;mmmmBABABABAq0;BABmttmmmmttABtttABAmmmBmAmmmmmmABmmmABAmmAmmmAmmAmAmmBmABtttABAmmmBmAmmmmmmABmmmAmmBmABtABAmmmBmAmmmmBmAmmmBmABABBmmmBmAmmmBmAmmm", tieT% scC21 3 6 "m")
theorem rC2156 : qC2156.run scC21 [qC2155] aC2156 [fC2156a, fC2156b, fC2156c] = true := by decide +kernel

noncomputable def aC2157 : Tr := tieT% scC21 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmCmAmmmmBmCmBAAmmmmmm"
noncomputable def fC2157a : Tr × Tr := (tieT% scC21 3 1 "m", tieT% scC21 3 2 "BmBmm")
noncomputable def fC2157b : Tr × Tr := (tieT% scC21 3 3 "m", tieT% scC21 3 4 "m")
noncomputable def fC2157c : Tr × Tr := (tieT% scC21 3 5 "m", tieT% scC21 3 6 "m")
theorem rC2157 : qC2157.run scC21 [] aC2157 [fC2157a, fC2157b, fC2157c] = true := by decide +kernel

noncomputable def aC2158 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2158a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2158b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2158c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2158d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2158e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2158 : qC2158.run scC21 [] aC2158 [fC2158a, fC2158b, fC2158c, fC2158d, fC2158e] = true := by decide +kernel

noncomputable def aC2159 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2159a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2159b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2159c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2159d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2159e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2159 : qC2159.run scC21 [] aC2159 [fC2159a, fC2159b, fC2159c, fC2159d, fC2159e] = true := by decide +kernel

noncomputable def aC2160 : Tr := tieT% scC21 5 0 "AmBmBEmEABEABEBAAmmmmmmmmmmmm"
noncomputable def fC2160a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2160b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2160c : Tr × Tr := (tieT% scC21 5 5 "Amm", tieT% scC21 5 6 "m")
noncomputable def fC2160d : Tr × Tr := (tieT% scC21 5 7 "Amm", tieT% scC21 5 8 "m")
noncomputable def fC2160e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2160 : qC2160.run scC21 [] aC2160 [fC2160a, fC2160b, fC2160c, fC2160d, fC2160e] = true := by decide +kernel

noncomputable def aC2161 : Tr := tieT% scC21 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC2161a : Tr × Tr := (tieT% scC21 5 1 "m", tieT% scC21 5 2 "m")
noncomputable def fC2161b : Tr × Tr := (tieT% scC21 5 3 "m", tieT% scC21 5 4 "m")
noncomputable def fC2161c : Tr × Tr := (tieT% scC21 5 5 "m", tieT% scC21 5 6 "m")
noncomputable def fC2161d : Tr × Tr := (tieT% scC21 5 7 "m", tieT% scC21 5 8 "m")
noncomputable def fC2161e : Tr × Tr := (tieT% scC21 5 9 "m", tieT% scC21 5 10 "m")
theorem rC2161 : qC2161.run scC21 [] aC2161 [fC2161a, fC2161b, fC2161c, fC2161d, fC2161e] = true := by decide +kernel

noncomputable def tC210 : Tr := srch% scC21 nC210 "rrrttttttttttt3m2m1m0mt5m4m3m0mm02mmm3m2m1m0m5mm3m2m1m0m5mm3m2m1m0mm3m2mm3mmmtmmt3m2m1mmt3m22mm1mm3tm5mm122m5mm5mm0mtm5m0mmtt1tt33m2mm25m2mm1m5mm3mm3mm0tmmtt5m4m3m1mm5m4m3m2mmt5m4m3m0mmt2m1mmt4mmmt3m02mmm23mm1mmt3tmm2tmm1m0mm23t5mm5mmt2mm2mm1tmm0tmmtm5mmttt3t5mmm2t2mmm01tmmmt5mmm035mm22mm1mmtm5mm0t3t5mmm2tmm1tmmm35m4mm25mm11mmmtmt5mmmtt35m4mm25mm11mm0m3mm035mm23mm1mm0mmt34mm21mm11mm0m5m4mm3tmm2tmm01tmmm5mmttt3t5mm5mm2tmm1tmm0tmmttmm2mm3tmm02tmm1mmtmmt3tmm2m1m0mtmm3tmm2m1m0mtmmtt3m2m01mmm3m2m1m0mmt3m2m1m0mm3m2m1m0mmtttttmtmmtt3mm03mmmt3m2m1mm3tm4mm25mm1m00m5mmmtt3tt53mm40mm1mmmm2tt5m4mmmmt1t31m0mmmm0t0m5m4mmmt5m4m3mm35mm2m1mm1m0mt5m0m0mmt5m0mm0mm3tm5mmt2m1m0mm2m1m0mmt3t5mm5mm12tmmt1mmm0tmmt0mm5mm3t5mm5mm02t5mm2mm1tmmtmmtmmttt3t53mm4mmm2t3mmm1t1mmm0mttmmm023tmmm1mmtm0mmt3t5mm5mm02tmm1tmmtmm4mm345mmm2tmm1m0m1mmtt35mm24mm1m0mtmm3m2m1m0mtmmt3m2m1m0mm235mmm1m0mmttt3tmm2tmm1tmm0tmmtmm3tmm2m1m0mtmmt3m2m1m0mtmm3m2m1m0mmtt3m2m1m0mm3m2m1m0mmt3m2m1m0mm2m1m0mmtttttmt2m1tmtm2mmmt242m1mm32mmm11t4mmtmm3mm0t3mmt04mmmmt4mmt0mmmt2mmmtt1mm2mmt2m1mm2m0mmtt2ttmm4mm1tmmt0mm0mmttt12mt1mmm0mm2mm02mmm2m1mmt2tmm1m0mm12tmmtmm0mmttt2tmm1tmmt0mmm2m1m0mmt2m1m0mm12mm0mmtt2tmm1m0mm02m1mmm2m1m0mmttt12mm0mm2m1mmt02m1mmmt2m1mmmttmmmttttmttm2m1mm2tm3mm1tmtmm0tmmtm4mmtt2tm4mm01tmmtm4mmtmttmmm2t42mm3mm0ttmmmm1ttm04mmm4m3mm0ttm0m4mmt4m0mm3mmt0mm4m3mmt2tm4mm1m0tmmt34mm02m1mmm0m1tmmmt24mmt01mmttttt0m4m0mmmmmmm01mmm242mm3mm10mm00mm0mmttt12t4mm4mmtmm0tmmt4mm4m3mm2t4mm4mm1t1mmmt0m0mm0m4mmt12mm0mtmtmm24mm1m0mtmtmmt2tt3mmmm1ttmmm0ttmmmt4mm0mm2tmm1tmmt0mtmm0mmttt2tmm1m0mtmm2tmm1m0mmt2m1m0mm2m1m0mmtt2m1m0mm2m1m0mmt2m0mm0mmtttttttmtmmmtmmtt1mm1tm230mmmm0tmmt3mm2m1mmtt113m2mtmtt3m2m11mmmmm30mmm003mmm3m2m1m0m3mm1mm1mmttt1mm013mmtmmm1tmtmm0t3mm2mmtmmtt13mm00mmm1mm1tmm0mmttt1tmm0mm1tmm0tmmm1tmm0tmmmt1tmm0tmmm1m0mmttt1m0mm1m0mmt01mmmmtmmrttttmttm2m0mm2tm3mm0t1mm1tmmmtm4mmtt2tm4mm1tmm0tmmtmttmmm2t41mm3mm1tmm4mm01ttm1mm4m3mmt4mm14mmmt1mm014mmmmt2tm4mm01mmt04m13m2mmmm1m0m4m1mmt24mmt1mttttt0m1m0m0mm0mm0mm0mm0mm0mm1m0mm242mm3mm011mm2mm1mmttt02t4mm4mm1tmmtmmt0mm4m3mm2t4mm3mm01t0mmmtmmt1mm4mmt2m01mmtmtmm24mm01mmtmtmmt2tt3mmmm0t1tmmm1mmt4mm1mm2tmm0t1mmmttmmmttt2tmm01mmtmm2tmm01mmmt2m01mmm2m01mmmtt2m01mmm2m0mmt2m1m0mm1m0mmtttttt2mmmmtm2m14mmmtt2m1mtmtt0mmmm2mmt2m1mm2m14mmmttt2m1tmm0mtmm2m1tmmt0m4mm0mmt2m01mmm2m1m0mmt2tmm1tmm0tmmtmm2tmm1tmmt0mm0mmttt2mt1m0mm1m0mm2m1m0mmt2m1m0mm2m1m0mmtt2m1m0mm2m1mmt2m1mm2m1mmtttttmttmmttmmmtt1mm1m0mmt1mm1mmttt01mmm13mm0mmt13mm0mm1m0mmtt1m0mm1mm01tmmmmttt1tmm0mm01tmmtmmm1tmm0mmt1tmm0mm1mmttt1mm1mmt1mmmmtttttmrttmmmmttt0mmmmmtt0mmt0mm02mmmt0t2mm0mm1mm0t2mm2m1mmmtt0tt02m1mm2mm2m01m02m1mtm02m1mtmtmt2mm202mmmmmmmtt02m10mm2m10mm02m10t02tmtm1m1m2mmmm21m0t021mtm1mtm2m0mmmmttt021m1m2m0mmmmmmmm10mm0tmtmmt2mmttt2mmmmmm0rmmmt2m1m00tmtm2mmmm2m1tmttt01m2m01m2m02m1m0rmmmmmmmmmmt02m10t021mtmtm2m1m0rmmmmtm1tm2m1m0rmmmmtm210rmmmmmmmt21m00t2m1mrmmm21mrmmm1rmmmrmmmmm100t2m1mrmmm21mrmmm1rmmmrmmmmm0t210rmmmm0rmmmm10rmmmmm210rmmmm0rmmmrmmm10rmmmrmmm0rmmmrmmm2m1mm21m0t21m0rmmmm10rmmmm0rmmmrmmm21m0rmmmm10rmmmm0rmmmrmmmm10t21m0rmmmm10rmmmm0rmmmrmmm21m0rmmmm10rmmmm0rmmmrmmmm0rmmm2tm1m0rmmmmt1m0rmmmm10rmmmm0rmmmrmmmmt0tm20tm20rmmmmmmmm0t20t20rmmmm10rmmmmm20rmmmm10rmmmrmmm0rmmmrmmm2m1mm10tm210rmmmrmmm0rmmmm10rmmmmmmm20rmmm2mt1m0rmmmm10rmmmm0rmmmrmmm10rmmmt210rmmmmmm210rmmmrmmm0rmmmrmmm10rmmmrmmm0rmmmm0t20rmmmmm20rmmmrmmm10rmmmrmmm0rmmmmtm20rmmmmmtm2m102mmmmmttt0202m1m02m1m0rmmmmmm012012m1m0rmmmm201rmmmrmmmm10rmmmm0rmmmrmmmm10201rmmmrmmmm10rmmmm0rmmmrmmmm0210rmmmrmmm0rmmmrmmm10rmmmrmmm0rmmmrmmm21m0rmmmm10rmmmm0rmmmrmmm2020rmmmrmmm10rmmmrmmm0rmmmrmmm2m10rmmmm0rmmmrmmm01210rmmmrmmm0rmmmrmmm10rmmmrmmm0rmmmrmmm20rmmmrmmm10rmmmrmmm0rmmmrmmm1210rmmmrmmm0rmmmrmmm10rmmmrmmm0rmmmrmmm20rmmmrmmm10rmmmmm1m2m10021mrmmm1rmmmmmmmmmmmm2mmmmttm2mmtt2mmmm0tm2mmtmmtt02m1mmtmm02mm0mm0tmmt2mmtmmttt00mmm0tmmtmmt0mm0mmt0tmmm0mmttt0mm0mmttmmmm"
theorem cC210 : scC21.run [] [] tC210 nC210 = true := by decide +kernel

noncomputable def tC211 : Tr := srch% scC21 nC211 "rrrttttmt2mm2tmtmmt1m0mm1m0m4mmtt2tmm1tmm0tmmtmttmmm2t4m32mmm0tmmm1t1mm4m3m2mm0t2mm3mmt3mm03mmmt2tmm1tmm0mt4m3m1m0mm3m2m1m0m4m3mtmmt24mmt1mttttt0m3m1m0m0mm0mm0mm0mm0mm0mm1m0mm234mmm10mm01mm3mmttt2t4mm4mm1tmm0tmmt1mm4m2mm2t2mm4mm1t2mmm0tmmt3mm4mmt2m1m0mtmtmm24mm1m0mtmtmmt2ttmmm1ttmmm0tmmt4mm3mmt2m1m0mtmm2m01mmmttt2tmm1m0mtmm2tmm1m0mmt2m1m0mm2m1m0mmtt12mm0mm2m1m0mmt2m1m0mm2m1m0mmtttttttmmmmtm2tmm1mmtt2m1mtmtt0mmmm2mmt2m1mm24mm1mmttt2tmm1m0mtmm2tmm1mt0m4mm0mmt2m1m0mm2m1m0mmt2ttmmm1tmm0tmmtmm2tmm1tmmt0mm0mmttt2m1m0mtmm2m1m0mmt2m1m0mm2m1m0mmtt2m1m0mm2m1mmt2m1mm2m1mmtttttmttmmt1mmmtt1mm1mmt1mm1mmtt1tmtmm0tmmtmm1tmmt0mm0mmtt13mm0mm1mm1tmm0mmttt1tmm0mm1tmm0mmt01mmm1m0mmt1tmm0mm1mmttt1m0mm1mmt1mmmmrtttttttmmmmtm2tmm01mmmtt2m0mtmtmm02mmmt2m01mmm24mm01mmmttt2tmm01mmtmm2tmm01mmt2mmmt2m01mmm2m01mmmt2ttmmm0t1mm1mmtmm2tmm0t1mmmtmmttt2m01mmtmm2m01mmmt2m0mm2m0mmtt2m0mm2m0mmt2m0mm2m0mmttttttttttt2m1m0q0;q1;2m1m0m4m3m1m0mm1m0m1mm1m0m0mm1mmmmmttm1mm2tm1mm1m0tmmmtt12mmt0mmtt0mmmm2mt1mm1mmt2m1m0mm2tmm1m0mmttt1m0mtmmt1m0mm2m1mm2tmmt1m0mm01mmmtt2m01mmm2m1m0m1mmt2m0mm2m1mmttt2m1m0mm2m1m0mmt2m1m0mm2m1m0mmtt1m0mm2m1mmt2m1mm2m1mmtttttmttm1mmtt01tmmmtmmmmtmtm1mmttt01mmm013mmmm1mmt1mm1m0mmttt1m0mm1m0mmt1mm1mmtt1mm1mm1mmttt1mm1mmt1mmmmttttmtmtt0mmmmtt0mtmm0tmmmtt0tmmtmm0m1mm0tmmt1mmmttt0mm0mmt0mmmt0mm0mmtttmmtmmmrrtttttttmmmmtm012tmmmmmtt1m0mtmtmm01mmmt012mmmm124mmm0mmttt12tmmm0mtmm12tmmm0mt4mmmt12mm0mm12mm0mmt1t2tmmm2mm0tmmtmm1t2mm2mm0tmmtmmttt12mm0mtmm12mm0mmt12mm0mm12mm0mmtt1mm1mmt1mm1mmttttttttttt2m1m0q2;q3;1m0m4m03mmm2m0m2mm2m0m2mm2mmmmmttm2mm12tm2mmm0tmmmtt2m1mt0mmtt0mmmm12mm0mmt12mm0mm12tmmm0mmttt2m1m0mtmmt2m1m0mm12mmm1t2mm2mmt0mm0mmtt12mm0mm1m0m3mmt12mm0mm1mmttt12mm0mm12mm0mmt1m0mm1m0mmtt2m1m0mm1mmt1mm1mmtttttmttm1mmtt1tmm0mtmmmmtmtm0mmttt1mm13mm0mm01mmmt01mmm01mmmttt01mmm01mmmt01mmm0mmtt0mm0mm01mmmttt0mm0mmt0mmmmrttttttttttt2m1m0q4;q5;02m1mm4m3m2m1mm2m1m0m2mm2m1m0m4mm2mmmmmttm2mm02tm2mm1mtmmmtt2m0mtmt4mmm012mmmmt02m1mmm02tmm1mmmttt2m0mtmmt2m0mm012mmmm0t12mmm2m1mmtmmtt02m1mmm02mm3mmt012mmmm02mmmttt02m1mmm02mmmt02mmm02mmmtt2m0mm02mmmt0mm0mmtttttmtmmtt2mm2mm12mm0mmtt2mt1mm0mm12tmmtmm0mmt2tmm1m0mt4mmm2tmm1tmm0tmmtmmttt12mm0mtmmt2m1m0mm12mmmt02m1mmm2m1m0mtmmtt2m1m0m4mm2m1m0m4mmt2m1m0mm2m1m0mmttt2m1m0mtmm2m0mmt2m1mm2m1m0mmtt2m1m0mm1mmt1mm2m1mmtttttmt1m0mmtt13mtmm0mt3mmmmmttm1mmtm1mmttt1mm01mmm1mmt1m0mm1mmttt1mm1mmt1mm1mmtt1mm0mm1mmttt1mm1mmt1mmmmttttttttt0q6;q7;0m2mmmmmmt0mmttt0mmmmmtt0mm0mmt0tmmm0mmttt0mm0mmtmmt0mmmtttmmtmmmrtrttttmtmttmmmtt1mm1tmmmt1mtmm1mmttt1m0mm1m0mtm2mm1tmm0tmmtmmtt1m0mm1mm1m0mmttt1m0mtmm1m0mtmmt1m0mm1m0mmtt1m0mm1mm0tmmmttttmttm0tmmmtt0m3mm1mmmttmmt0mm0mmttt0tmm2mm0m23mmm1mtmmtt1mm1mm1m0mmttt1m0mtmm1m0mmt1mm1m0mmtt1mm1mmt1mm1mmttttttmmmmtt0mmmt0mmmtt0mmmtmmtttmmmtmmtttmmtmmmtttttmmttmt0mm0mmtmmtttm0mmt0mm0mmttt0mmmm0mmttt0mm0mmt0mmmttmmtmmtttmmtmmmtttttmttmmmtmtmmtttmmmtmmttmmmtmm"
theorem cC211 : scC21.run [] [qC212, qC213, qC214, qC215, qC216, qC217, qC219, qC2110] tC211 nC211 = true := by decide +kernel

noncomputable def tC212 : Tr := srch% scC21 nC212 "3t43tm43m02mmmm2tm342m1m0mmm42mmm1tm3mm0tm340mtm43mmmm42m1mmmt3m40mmm43m12tm32mmmm0mt3mm2mm3m2mm3m2m1m0mm43tt43m2m1m0m3m42m1mmm2mmmm0tt2341m0m3m42m1mmm2m1mm42m1m0m341mmmm2mm131m40m341mmm2mmm241m0mmmm340m30mm42mmmm240m430mmmmm410m341mmmmmmmmt34t403m2mmtm3mtm2mm3m2mm3tmm42tt42m1mmmmm0tt1341mmmm3mmmmt3mt402mmmm243m42mmmm1m0m43m2m1m0m4rmmmmm3t443m2mmmmm2t4342m1m0mrmmm2mm42m1m0mrmmm2mmmm1tmm0t43m240mrmmmm1m40mrmmmmmm4t34rmmmm24rmmmrmmm14rmmmm04rmmmrmmm4rmmmrmmm3mrmmmt41mmm3m2m1m0m4rmmmrmmm2tmm1m0mtm3m2m4tm1m0m3m2mmmtm43m2mmm24t32m41m0mtm432mmmmm2m1mm342tt432mmmmmm1tt243mmmmmm0ttmmmt243tm432mmmmmm43t1m0m2mm1m02mm243rmmmmm1m0m43rmmmmmmm2t43432m1m0mrmmm2mm32mmmmmm1tmm0t432430mrmmmmm1m430mrmmmmmmmm43t432rmmm1rmmm0rmmmrmmm2rmmm1m0mrmmm23rmmmm1m0m3rmmmm2m1m0m43rmmmrmmm3rmmmrmmmt2mm2m1m0m43rmmmmm3t2mm2m1m0m43rmmmmmm2m1m0mtm432mmmm2m1ttmmm0m4tm342m1tmmmmmmtm432mmmm14t3m241m0mmmm31m0ttmmm4t1m043mmmm431tmm0tmmt1m0m43rmmmmm1m0m43rmmm2rmmmrmmm3rmmm2rmmmrmmm1tmm2t0mm0m1m0m432rmmmrmmm2rmmmm32rmmmmm0t1m43mmmmt143mmmm1m0mm3tm1m0m1m0m43rmmm2rmmmm3rmmmm1m0mmtm1mm21tmm40tmmtm421tmm0mm31m0mtm1m0m432mrmmm2mmmm31mmm0mm41m0tmmt3mm31m0tmm4tm31mmmtm1m0m43mmm241mmmmmtm43mmm04t430mtm0m43mmm2mmm430tmmt0tm43mmm43tm043mmm43rmmm2mm3mm2mm3mm0t4343mmm2m14mmm3mmm43t043rmmm2mm3mm43rmmm2rmmm1mrmmm3rmmm2mm0m43rmmm2rmmm1rmmmrmmm3rmmm2rmmm1rmmmrmmm2t0m432mmmm0m432rmmm1rmmmrmmm2m1rmmmm32m1rmmmmmtm10m431rmmmrmmm21mmm31mmm3mm3t0m43mmm0m43rmmm2m1rmmmm3mmtm2m1mm20tmmtm30m2m41tm10mmmmm0m42mmm10tmmt3mm30m41tm0m43mm3m2mmmtm10mmm41mmmm30mtmtm0m43mmm20mmmm4t43t43mmmt43m2mm1mm4341mmm2mm3mm2m1m0mm3m2mm43t423t43m2mm3mm43rmmm2rmmm1m0mrmmm3rmmm2mmtm432mmmm1m0mt4mm43m2mm3mm3tm43mmm2mm43t43rmmm2rmmm1rmmm0rmmmrmmm3rmmm2rmmm1m0mrmmmrmmm2t432rmmm1m0mrmmm2mm32mmm432rmmm1rmmm0rmmmrmmm2rmmm1rmmm0mrmmm32rmmm1rmmm0mrmmm2m1mm1tm431rmmm0rmmmrmmm21rmmm0rmmmrmmm1m0mrmmm31rmmm0rmmmrmmm21m0mrmmmm0t430mrmmm2mm3mm430rmmmrmmm20mrmmm1m0mrmmm30mrmmm2m10mrmmmmt43rmmm2rmmm1m0mm23rmmmmm43rmmm2rmmm1rmmm0rmmmrmmm3rmmm2rmmm1rmmm0mrmmm3t423rmmmmm3mm43rmmm2rmmm1rmmm0mrmmm3rmmm1mm2tm432m1mmmm1tm431m0mrmmmmmt0m43mmm043mmm43rmmm2m1mm3mm2t342mmmm342tm432m1mmmm1tm4321m0mrmmm1mm21mmm3m2m1mm0tm432mmmmt32mmm432rmmm1m0mm2mm32m0mmm12mmm402mtm134mmmmmm1t34mmm3401tm4m31mmmmm1tm43m2mmmm24m1mmm0t3mm340mtm43mmmm2mmt3mm34mtm3mm2m1mm3t43mmm43tm43mmm12mmm3mm2m1tm3mtm2m41mmm0mtm43mmmt43mmm43m2m1mm3mmrmmm3ttmmm2ttmmm1ttmmm0ttmmmt43m0mm3mm43m2m1m0mt43mmmt43mmmm3m2m1mm2t42m1m0mtm2m41mmm32mmm42tt42m1mmmmm1ttmmm0tt42mmmmmt24tm42m1m0tmmmmm14tm241m0mtmtm1m0mmmmm40tm240mtm0m4mmm0ttmmmmt2m1mm2m14mm0m4mm30mmm2tmm1m0m4t24t42tmm1tmmm3m2mmt42m1m0m2mm32m1m0mm2m1m0m4mmm3tmt432mm2m1mm3mmmtmtmm14t24m31mmmmt241m0mm31m0m4mm1mm4m31m0mmmm3t2m431mmmmt431mmmmmtmtmm04t2m14mmmt420m4mm10mmm2m1mmm3t2mmt2mmmm4t2m1mmt2m1mm24m332mmmm141mmm04m32mmmm3tm430tm2m12mmmmmmmt2m1m0m42m1m0m4m3tm2m1mmm32m431m0mt32mmm2m31m0mmm1mm31mmm2m1mmm3t423mm1m03mmm2mmt432m1m0mm2m1mm2mmmt42mmmt42m1m0m342mmmm32mmmm30ttmmmtm432m1m0mtmtmm2mm32mmm2mm1tm40tmmt41m0tm41mmmtm1m04m3mmmm1m0m4t14m3tmt4mmmm04t1m4mmt1m4m3mmm3tmt143mmmmm2mm4tm41m0tm2mmmm3tm1mmmt41m0m1m0m4tm1mm3t1mm1m0mmm1m0m31m0m4m3t1mm1m0m4mmmmm3t431m0mtm1mmmmt41m0m31m0m43mmm2mm1m0m3mmmmm0t40mtm4mmm40tmmt04mm4tm40mmm3m2mm40mt04tmt4mmm3m2mm4tm04m3mmm3tm0m43mmmmt0m40m4m3mm30m43t0mm0m4m3mm2mm3mm2tm0m4mm1mmm30mtmt40m3m2mmmm0m2t4mmt420mmmmm1mm30mtm40m3m2mm0m3mm2mmt4tm4m3mm3m2mm4t4m3tm43mmm2mm4t4m3tm4m3mmm4tm0t4m3m2mm4mmm3t43mm3tm0mm2mmt434m3mmm343m2mm3mm2m1mm43m2m1mm3m2m1m0mm2tm42tmmtm1m0mm32mmm1tm41mmmm3t43m2mm3mm43t43mmm43tmm0tmmm3mm2m1m0mm3m2m1mm2tm42mm3m2mm1tm4mm0mm3t43mmm43tm43mmm2m1mm3mm2tm402mmmm1m0mm"
theorem cC212 : scC21.run [] [] tC212 nC212 = true := by decide +kernel

end AK
