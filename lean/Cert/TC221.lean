import Cert.TC220

/-! # The search tree of box C22, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC220 : Tr := tieT% scC22 5 0 "AmABmBBCmCCDmDDEmEEAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC220a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC220b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC220c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC220d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC220e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC220 : qC220.run scC22 [] aC220 [fC220a, fC220b, fC220c, fC220d, fC220e] = true := by decide +kernel

noncomputable def aC221 : Tr := tieT% scC22 5 0 "AmAEmEEBmBBCmCCDmDDAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC221a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC221b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC221c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC221d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC221e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC221 : qC221.run scC22 [] aC221 [fC221a, fC221b, fC221c, fC221d, fC221e] = true := by decide +kernel

noncomputable def aC222 : Tr := tieT% scC22 5 0 "AmABmBBCmCCDmDDEmEEADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC222a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC222b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC222c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC222d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC222e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC222 : qC222.run scC22 [] aC222 [fC222a, fC222b, fC222c, fC222d, fC222e] = true := by decide +kernel

noncomputable def aC223 : Tr := tieT% scC22 5 0 "AmABmBBCmCCDmDDEmEEACDEBCAAmDmmmmmmmmmmmmmmmmmm"
noncomputable def fC223a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC223b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC223c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC223d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC223e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC223 : qC223.run scC22 [] aC223 [fC223a, fC223b, fC223c, fC223d, fC223e] = true := by decide +kernel

noncomputable def aC224 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCmmmABmCmmmmmBmAmmmmmmBmCmBCBmCmCABAmmmmmmm"
noncomputable def fC224a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC224b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC224c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC224 : qC224.run scC22 [] aC224 [fC224a, fC224b, fC224c] = true := by decide +kernel

noncomputable def aC225 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCmmmABmCmmmmmBmAmmmmmmBmCmBCBmCmCABAmmmmmmm"
noncomputable def fC225a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC225b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC225c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC225 : qC225.run scC22 [] aC225 [fC225a, fC225b, fC225c] = true := by decide +kernel

noncomputable def aC226 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC226a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC226b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC226c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC226d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC226e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC226 : qC226.run scC22 [] aC226 [fC226a, fC226b, fC226c, fC226d, fC226e] = true := by decide +kernel

noncomputable def aC227 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC227a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC227b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC227c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC227d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC227e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC227 : qC227.run scC22 [] aC227 [fC227a, fC227b, fC227c, fC227d, fC227e] = true := by decide +kernel

noncomputable def aC228 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC228a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC228b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC228c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC228d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC228e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC228 : qC228.run scC22 [] aC228 [fC228a, fC228b, fC228c, fC228d, fC228e] = true := by decide +kernel

noncomputable def aC229 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC229a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC229b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC229c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC229d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC229e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC229 : qC229.run scC22 [] aC229 [fC229a, fC229b, fC229c, fC229d, fC229e] = true := by decide +kernel

noncomputable def aC2210 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2210a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2210b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2210c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2210d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2210e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2210 : qC2210.run scC22 [] aC2210 [fC2210a, fC2210b, fC2210c, fC2210d, fC2210e] = true := by decide +kernel

noncomputable def aC2211 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2211a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2211b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2211c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2211d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2211e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2211 : qC2211.run scC22 [] aC2211 [fC2211a, fC2211b, fC2211c, fC2211d, fC2211e] = true := by decide +kernel

noncomputable def aC2212 : Tr := tieT% scC22 2 0 "AmABmBBABAAmBmmmmmmmm"
noncomputable def fC2212a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2212b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2212 : qC2212.run scC22 [] aC2212 [fC2212a, fC2212b] = true := by decide +kernel

noncomputable def aC2213 : Tr := tieT% scC22 3 0 "AmABmBBABAAmBmmmmmmmm"
noncomputable def fC2213a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "m")
noncomputable def fC2213b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2213c : Tr × Tr := (tieT% scC22 3 5 "AmABmBBABABAq0;Bmttmmmmmmmmmm", tieT% scC22 3 6 "m")
theorem rC2213 : qC2213.run scC22 [qC2212] aC2213 [fC2213a, fC2213b, fC2213c] = true := by decide +kernel

noncomputable def aC2214 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmmmmmBmCmBCBmCmBACAmmmmmmm"
noncomputable def fC2214a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2214b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2214c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC2214 : qC2214.run scC22 [] aC2214 [fC2214a, fC2214b, fC2214c] = true := by decide +kernel

noncomputable def aC2215 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2215a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2215b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2215c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2215d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2215e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2215 : qC2215.run scC22 [] aC2215 [fC2215a, fC2215b, fC2215c, fC2215d, fC2215e] = true := by decide +kernel

noncomputable def aC2216 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2216a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2216b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2216c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2216d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2216e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2216 : qC2216.run scC22 [] aC2216 [fC2216a, fC2216b, fC2216c, fC2216d, fC2216e] = true := by decide +kernel

noncomputable def aC2217 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2217a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2217b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2217c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2217d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2217e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2217 : qC2217.run scC22 [] aC2217 [fC2217a, fC2217b, fC2217c, fC2217d, fC2217e] = true := by decide +kernel

noncomputable def aC2218 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2218a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2218b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2218c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2218d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2218e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2218 : qC2218.run scC22 [] aC2218 [fC2218a, fC2218b, fC2218c, fC2218d, fC2218e] = true := by decide +kernel

noncomputable def aC2219 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCmmmABmCmmmmmCmAmmmmmmBmCmBCBmCmBACAmmmmmmm"
noncomputable def fC2219a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2219b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2219c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC2219 : qC2219.run scC22 [] aC2219 [fC2219a, fC2219b, fC2219c] = true := by decide +kernel

noncomputable def aC2220 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCmmmABmCmmmmmBmAmmmmmmBmCmBCBmCmBACAmmmmmmm"
noncomputable def fC2220a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2220b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2220c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC2220 : qC2220.run scC22 [] aC2220 [fC2220a, fC2220b, fC2220c] = true := by decide +kernel

noncomputable def aC2221 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2221a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2221b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2221c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2221d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2221e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2221 : qC2221.run scC22 [] aC2221 [fC2221a, fC2221b, fC2221c, fC2221d, fC2221e] = true := by decide +kernel

noncomputable def aC2222 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2222a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2222b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2222c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2222d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2222e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2222 : qC2222.run scC22 [] aC2222 [fC2222a, fC2222b, fC2222c, fC2222d, fC2222e] = true := by decide +kernel

noncomputable def aC2223 : Tr := tieT% scC22 2 0 "Amm"
noncomputable def fC2223a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2223b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2223 : qC2223.run scC22 [] aC2223 [fC2223a, fC2223b] = true := by decide +kernel

noncomputable def aC2224 : Tr := tieT% scC22 2 0 "AmABmBBABAAmmmmmmmm"
noncomputable def fC2224a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2224b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2224 : qC2224.run scC22 [] aC2224 [fC2224a, fC2224b] = true := by decide +kernel

noncomputable def aC2225 : Tr := tieT% scC22 2 0 "AmABmBBABAAmmmmmmmm"
noncomputable def fC2225a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2225b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2225 : qC2225.run scC22 [] aC2225 [fC2225a, fC2225b] = true := by decide +kernel

noncomputable def aC2226 : Tr := tieT% scC22 2 0 "AmABmBBABAAmmmmmmmm"
noncomputable def fC2226a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2226b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2226 : qC2226.run scC22 [] aC2226 [fC2226a, fC2226b] = true := by decide +kernel

noncomputable def aC2227 : Tr := tieT% scC22 2 0 "AmABmBBABAAmmmmmmmm"
noncomputable def fC2227a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2227b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2227 : qC2227.run scC22 [] aC2227 [fC2227a, fC2227b] = true := by decide +kernel

noncomputable def aC2228 : Tr := tieT% scC22 2 0 "Amm"
noncomputable def fC2228a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2228b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2228 : qC2228.run scC22 [] aC2228 [fC2228a, fC2228b] = true := by decide +kernel

noncomputable def aC2229 : Tr := tieT% scC22 1 0 "AmAAAAmAmmmmm"
noncomputable def fC2229a : Tr × Tr := (tieT% scC22 1 1 "m", tieT% scC22 1 2 "m")
theorem rC2229 : qC2229.run scC22 [] aC2229 [fC2229a] = true := by decide +kernel

noncomputable def aC2230 : Tr := tieT% scC22 2 0 "Amm"
noncomputable def fC2230a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2230b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2230 : qC2230.run scC22 [] aC2230 [fC2230a, fC2230b] = true := by decide +kernel

noncomputable def aC2231 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmmmmmBmCmBCBmCmBACAmmmmmmm"
noncomputable def fC2231a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2231b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2231c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC2231 : qC2231.run scC22 [] aC2231 [fC2231a, fC2231b, fC2231c] = true := by decide +kernel

noncomputable def aC2232 : Tr := tieT% scC22 2 0 "Amm"
noncomputable def fC2232a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "m")
noncomputable def fC2232b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2232 : qC2232.run scC22 [] aC2232 [fC2232a, fC2232b] = true := by decide +kernel

noncomputable def aC2233 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmCmAmmmmmmBmCmBCBmCmBACAmmmmmmm"
noncomputable def fC2233a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2233b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2233c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC2233 : qC2233.run scC22 [] aC2233 [fC2233a, fC2233b, fC2233c] = true := by decide +kernel

noncomputable def aC2234 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2234a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2234b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2234c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2234d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2234e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2234 : qC2234.run scC22 [] aC2234 [fC2234a, fC2234b, fC2234c, fC2234d, fC2234e] = true := by decide +kernel

noncomputable def aC2235 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2235a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2235b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2235c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2235d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2235e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2235 : qC2235.run scC22 [] aC2235 [fC2235a, fC2235b, fC2235c, fC2235d, fC2235e] = true := by decide +kernel

noncomputable def aC2236 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2236a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2236b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2236c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2236d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2236e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2236 : qC2236.run scC22 [] aC2236 [fC2236a, fC2236b, fC2236c, fC2236d, fC2236e] = true := by decide +kernel

noncomputable def aC2237 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2237a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2237b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2237c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2237d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2237e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2237 : qC2237.run scC22 [] aC2237 [fC2237a, fC2237b, fC2237c, fC2237d, fC2237e] = true := by decide +kernel

noncomputable def aC2238 : Tr := tieT% scC22 2 0 "AmABABmBmBmAAmmmmBBABAAmBAmmmBmABmmmmBmAmmmmBmBBmBABmmmmm"
noncomputable def fC2238a : Tr × Tr := (tieT% scC22 2 1 "m", tieT% scC22 2 2 "BmBmm")
noncomputable def fC2238b : Tr × Tr := (tieT% scC22 2 3 "m", tieT% scC22 2 4 "m")
theorem rC2238 : qC2238.run scC22 [] aC2238 [fC2238a, fC2238b] = true := by decide +kernel

noncomputable def aC2239 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBABAAmBAmmmBmABmmmmBmAmmmmBmBBmBABmmmmm"
noncomputable def fC2239a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2239b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2239c : Tr × Tr := (tieT% scC22 3 5 "AmABABmBmBmABmAq0;mmmBBABABAq0;BmttABtttABAmmmBmBmmmmmmABmmmABmmmAmmAmmBmABtttABAmmmBmBmmmmmmABmmmmBmABtABAmmmBmBmmmmBmAmmmmBmBBmABABBmmmBmBmmmBmAmmm", tieT% scC22 3 6 "m")
theorem rC2239 : qC2239.run scC22 [qC2238] aC2239 [fC2239a, fC2239b, fC2239c] = true := by decide +kernel

noncomputable def aC2240 : Tr := tieT% scC22 3 0 "AmABABmBmBmAAmmmmBBCACmCmCmABAmmmmmCCABCAAmBCmmmABmCmmmmmBmAmmmmmmBmCmBCBmCmBACAmmmmmmm"
noncomputable def fC2240a : Tr × Tr := (tieT% scC22 3 1 "m", tieT% scC22 3 2 "BmBmm")
noncomputable def fC2240b : Tr × Tr := (tieT% scC22 3 3 "m", tieT% scC22 3 4 "m")
noncomputable def fC2240c : Tr × Tr := (tieT% scC22 3 5 "m", tieT% scC22 3 6 "m")
theorem rC2240 : qC2240.run scC22 [] aC2240 [fC2240a, fC2240b, fC2240c] = true := by decide +kernel

noncomputable def aC2241 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2241a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2241b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2241c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2241d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2241e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2241 : qC2241.run scC22 [] aC2241 [fC2241a, fC2241b, fC2241c, fC2241d, fC2241e] = true := by decide +kernel

noncomputable def aC2242 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2242a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2242b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2242c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2242d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2242e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2242 : qC2242.run scC22 [] aC2242 [fC2242a, fC2242b, fC2242c, fC2242d, fC2242e] = true := by decide +kernel

noncomputable def aC2243 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2243a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2243b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2243c : Tr × Tr := (tieT% scC22 5 5 "Amm", tieT% scC22 5 6 "m")
noncomputable def fC2243d : Tr × Tr := (tieT% scC22 5 7 "Amm", tieT% scC22 5 8 "m")
noncomputable def fC2243e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2243 : qC2243.run scC22 [] aC2243 [fC2243a, fC2243b, fC2243c, fC2243d, fC2243e] = true := by decide +kernel

noncomputable def aC2244 : Tr := tieT% scC22 5 0 "Amm"
noncomputable def fC2244a : Tr × Tr := (tieT% scC22 5 1 "m", tieT% scC22 5 2 "m")
noncomputable def fC2244b : Tr × Tr := (tieT% scC22 5 3 "m", tieT% scC22 5 4 "m")
noncomputable def fC2244c : Tr × Tr := (tieT% scC22 5 5 "m", tieT% scC22 5 6 "m")
noncomputable def fC2244d : Tr × Tr := (tieT% scC22 5 7 "m", tieT% scC22 5 8 "m")
noncomputable def fC2244e : Tr × Tr := (tieT% scC22 5 9 "m", tieT% scC22 5 10 "m")
theorem rC2244 : qC2244.run scC22 [] aC2244 [fC2244a, fC2244b, fC2244c, fC2244d, fC2244e] = true := by decide +kernel

noncomputable def tC220 : Tr := srch% scC22 nC220 "ssttttm2m1m0mm02tm4tm2m1mm32mtm1m0mmm1t1mm4m31mm2m1mmttm4mm04mm14mmmtm4m3mmt2t42tmm1ttmmm0ttmmmtm4m32mm2mm32tmm1ttmmm0ttmmmtm342m1mm2m1m0mtmtmm4mm1m0mmt4t2m1m0mm2mm32mt1mmm2m1mm41mm32mmm1t1tt24mmm4mmm0t4mt3mmmm34tm0mmt4m3mm31mm4m2m0mm2mt1mm1m0m4m3mmtt1m0m4m3mm4m1mm4m1mm0t0tt242mmmmmm134t4mm4m0mmm2mmmt14t0mmm3mmm4mmt4m3t2mm3m02mmm02m1tm2mmtm4mmtm3mm4t4m1mmttt3mm2mm4mm4mm3t43m2m1mm0t33mm2mmmtm3mmtt3mt2m1m0m4m4mt3mmm2m4m1mm4mt3mmm3mm2t4m32m1m0mmmtt1mt4m30mmmmmm01t1t4m3mmm0m4m3mmttt41m0mm1m30m4mtmm0mm1m0mm4mmmt40tmmm3mmttt40m0mm30mmm4mmmmt2m1m0mm4m3t4m3mm3m2m1mm2m1tm0mm0tm40mmmtm4m1mm2t42m1mm32mm2mm42m1mm32mm1mm1t0mm01m4mmmt04m0mm4ttmmm3mt2m1m0m0tt4mmmmt4m3m2m1m0mmttt4m3m1m0mm4m3mmt4mmmm2m1mt0mt4mmm0mm04m3mmt4m3m2m0mm4m1mmtt24t24mm0mm2m1m0mm30t2mm2mmm0t2mm1mmm1t4m3m1mm41mm31mm2mm00t3mm14mmm4m3mm4m1tmmm242tmm1tm4mm0tmmtm4mm32tm4mm1tmm0tmmtmm2tmm1tmm0mm114tmm3m2mm04m3m2mm4tmm3mm004m3m2mm4m3m2mm4m3mtm2mm2t42t42mm32mmmm1t4mmm0t4mmmt4m3mm2m31mmm3t1243mmm3mm03mm4mm2m1m0m3m4mm1t2m3mmmt0mm0m4mmt42m1m0m42mm32mm2mm32m1m0m432mmm3mm2m1m0m4mm42m1m0mm302m1mmm2m1mm1t41tmm0tmmt1mm1mm31tmm0tmmtmm21tmm0mtmm1m0mmt41m0m1m3mm31m0m3mm21m0mm1m0m4mm41mm231mm0mmm0t40ttmmmtmm30mtmm20mm10mm0mmt340m4mm0m4mm20mm10mm0mm04m3mm4m3mmt4tm3mm13tmm2tmmm0mm024t4m3mmt4m3mm4mm3t1mm43mm3mmt2m4mm32mmm1tmtmmtmmtmmttt2m1mm02mmm02t4m3mm42mtm0mm3tm2mmtmm1t1mm4tmm3mmtm04mmtmmtm2mmt2t342ttmmm0tmmtmm0t2m1mmmtmmt0tmmm2m0mm42m1m0mm3t02mmm02mmm2m0mm0t140tmmm0t3mmm3m2mm4tm0mmt3m2mm0m3m2mm141m0mm3tmm1m0mmt4m0m3mm24mmmtt4m3m2mm4m3m2m1mmt04m3m2mmm4m3m2m1mmt0241tmm0tmmm31t2mmm0mm2m1m0mm141m0mm31m0mm0t2mmm2mm0t4m3mm4mm4m3m2mmt04m3m2mmm4m3m2m1mm124t1m0mm2m1mm3t2m0mm2m1mmt02mmm2m1mm14m3mmt04mm24mmm4m3mm0t04mm4m3m1mm3mm04tm4m3mm3m2tmm1mtmmmttt13tm013mmmm21mm1mm0t3mm03mm3mmtm03mmmt01t3t13mm0mmmt21mm1mm2mm3mmt3m2mtmmmt3m2mmm013m2mmmm13t1m0mm1m0mmt21mm1mm21m0mmt1mmm0t3m0mmt3m0mm30mm0mmt03mmm3m2mmt1t301tmmmm21m0mm1m0mm3t01mmm1mm2t1mmm1m0mm0t20mmmt3m2mm3mmt3m2m1mmt3m2mm3mm13t1mm1m0mm21tmmtmmt1mm1mm0t13mmm03mm3mmt2mm3m1mmttt1t3m2mm3m2mm0tmmt2mmt0mm2mm131mm20mm1mm003mm3mmt0mmm1t231m0mm1m0mm1mm31m0tmmm21m0mm1m0mm0t3m2m1mm130mm20mmmmt3m1mm3m2mmt1t31t3m2mmm0t3mmmt3mm30mm2mm21tmm0tmmtmm0t1mmmt3mm2mm3t13mm0m31mm20mmm1m0mmt201mm32mmm1m0m3mm201mmm1m0mm0t30mtm0mm20tmmm10mmmt30m0m3mm02mm2m1mm30mm02mm2mmt3tm3mm2m1m0mm03t12mmm3m0mm2tm2mm1tmmtmmm13t1m03mmm1m0m2mm2t12mm0m2tmmm1m0m2mmt1m0mm1m0mm0t30mm02m1mm2m1mm30mm20mm10mm0mmt123t3mmt0mmmt0mmt2mmmtmtmm0tmm3mm3tmm2m1m0mtm0mmt0t2tm0mm10mmtmmt202mmm10mm0mm202mmm10mm0mmt2m0mmt2m1mm2m1mmt0t202m1mmm10mm0mm2m1mmt2m0mm2mm020mm10mm0mm2m1mm"
theorem cC220 : scC22.run [] [] tC220 nC220 = true := by decide +kernel

noncomputable def tC221 : Tr := srch% scC22 nC221 "rrrtttmttm3mmt4m2mm4m2m1mmtt24t4m2mm4m2mm3tm2mmtm2mm1tmm0tm0mmtmm44mtmm123tmmtmmm0mtmt4mmmt234t3mm4m2mmt4mm43mmmt32mmm2mm1tm4mm0tm3mmtmm4t4m3m2mmm2t32mm1mm3mm1tmm0t4mmmt3mm3mmttt0143mm23tm43mmm4mm4mmmt4m2mmt4m3m2m1mmm144mt2mm2mm234t2mm2mm3mm1tmmm4mm04mtmm4mmt424mmm2343mmm2mtmm11mm00mm2mm4t3m2mm4m2mm23t41mmm42mmmt4mm2mm1tmm03mm4m2mmt4tt4m2mmm4mm2t3t4mmmt2mmm32mmm1ttmmm0ttmmmt4mmtmm3t43mm4mm44mm4mmt24mm1m0mtmm2m01mm3mmttttttt3mmmmmmttmmt4mm4m2mmtt44mm23tm43mmtmtmmm1mm4m2m1mtmtmmt4m2mm4m23mmmttt4m23tmmm1mm244mm3tmmm1mmt44mm23mm1m0mtmm4m23mm1m0mmt4tmm23ttmmmtmm1tmmtmm4t4mmm123tmmtmmtmm0mtmmttttmt3mm13tm2mm2mmmtt3m1mm2mmt3m1mm3m2mmtt3m12tmmm0mm23t3m1mmtt3m1mmmmtmtmm1tmtmm0tmmtmmt13tmm2t3mmmtmm0tmmm0t1230mmmmm3m1mmtmmttt3tmm12mm0mm3ttmmm12tmmtmm0mm3tt3mm3mmtt3mmmmt12mtmm0mm012mmmmt23tmmtmm01mmm23tmmtmm1m0mmttttmttm3m0mm3tm3m02mmm12tm132tmmm2t1mm31mm2m1mmtmmmtm3m0mm0tm0m1mmtm3m1mmtt3tt2m0mmt2mmmm1t2t31mm2m1mmt1mmmt0m3m2mmt3mmmm0tt0m30m2mmmt0mt1mmmmmt3t3mm3m1m0mm02t31mmm31m0mtmmm1tm30mm01mmmt1mm30mtm3m0mm2mmt3mm23mtm3mm1m0mm3tt2m1m0mmmm1tt231m0mmm30mm0m2mmmm0tt30m0m3m2m1mtmm0m123mmmmmmt3t1mm3m2tmm0t1m2mmmt3mm3m2m0mtmm2t31m0mm1m0mm32m1tmm0tmmt2m0mm3mm2m1mm01t3m0mm31m0t3mmmtm1tmm0t3mmm3m2mm20tmmt3mm31mmm0t1mmmtm30mm2m0mmt130tm3mmm2mmm30t3m10mmmmt03mmm30tmmtm02mm2mm20mm0tmm1mm120tmmtm30t2mmm12mmm0tmm1mm0mtm31m0mm0m1mmmt3m1mm3t3mm3tm3mm2m1m0mtm3mm2tm32m1mm12mmm01tm31m0mm21mm1m0mmtm3mmt3mm3tm3mm2m1m0mm1ttt3t2m1m0m2m1mmm23t2m0m1m0mmt1mmm1mmt0m30m3m2mm230mmm3m21m0mmmt31mm1mmmmmm0ttt0mt320m30m2mm2mm0m10mm2mm12130m2m3mmm30mmm30m1m3mm20m13mmm0mm230mmmmt13m2mmmmmmmrmtt0mq0;mmmtt3m1m0mt2mmm3m1mm3m1mmt3mm3m1mmtt3m12tmmm0mm3t3mm3m1mm12tm32mmmt1mm3mm0tmmtmmt3t3m1mmtt3m1mmmm2t31mmmtt1mmmm1t1mmtt1mmmm0tmtmmt3mmm13m2mm0mtmt3mmmttt3tmm12mm0mm23t1mm3mmtmm1tmm0mmt3t3m2mm0mm1231mmmtm1mm0tmmtmm33mm2m1m0m3mmtt232mmm1m0m3mm3tmm12tmmm0mm3tm3mm12tmmtmm0tmmtmmtttmtmt2tmtmm01mmm2mmtt1mm2m01mmmt2tmt1mmm01tmmtmmtmm12t1mm1mmtm2mm0tmmtm1mmtttt12mm0mm2m1mm12tmmm0mmt2tmm01mtmmm022mm1mmmt2m01tmmmm2m01mmmrttttmttm0mm3tm3m2m1mm012tm032tmmm2t02mmm30mm2m0mm1tmmmmtm3m1mmmtm3m0mmtt3tt2m1mmt1mmmm0t12t30mm2m0mmt0mmmt1m3m2mmt3mmmt3mmttmmm2mmt3t3mm02mmm2t30mmm32m1m0mtmmm1tm31mm1mm0tm3mmt0mm03m2tm3mmmm3tt2m0mmmm0tt1230mmm31mm1m0m2mm3m20m0m2mmmt2mmmmt3t3m2mm3m2tmm1m0tmmt3mm3m2m1m0mtmm2t32m1mm0mm32m1tmm0tmmt2m1mm3mm2m1m0tmmm1t0mm31m0tmmtm1tmm0m3m2mm21tmm0mt3mm31mmm1m0mtm31mm2m1mm0tm30mtm0m3mm20mtm30m2mm2m1mmmt3m0mm3t3mm03tm3mm2mmtm3mm12tm032m1mm2mmmtm31mm21m0mm1mm0tm0m3mmtm3tm3mm2m1mm3tttt2m1m0m2m1mmmmmm2ttt3t1m0m0mmt0mmm2m0mmmmm1tttt1m30m1m3m0m2mm0m231m0mmm3m21mmmt31mm1mmmmmm0tttt30m0m3m2mm20m32m1mmm10m3m0m21mmmmt3mmmmmmrmtt0mq1;mmmtt3m0mt2mmm3m0mm3m0mmt3mm3m0mmtt3m02tmm1mmm3t3mm3m02mmm02tm32mmm1t0mm3mmtmmtmmt3t3m0ttmmmmtt3m0mmmm2t30mmmtt0mmmm01t0mmtt0mmmmtmtt3mmmmt3mmm3m02m1mmtmt3mmmttt3tmm012mmmm23t0mm3mmtmm01tmmmmt3t3m2mm2mm0230mmm1tm2mmtmmtmm33mm2m01mm3mmtt132mm2mm0m0mm3tmm02tmm1mmm03tm3mm2tmm1tmmtmmtmmttttmt2m0mm3tm3m2mm2m01tm3m2mmmt3mm2m1m0mmtt3t3mt2m1m0mmt2mmmm2t32m1m0mmtmt2mmmm0t13t1mmtmmt2m1mmtt1mmmm3mtmmmt3t3mm12mmm2m1t3mm13mm3m2mm0tm3mmt3m2mm23mm1m0mtm3mm3tt2m0m3mmmm2tt32m1m0mmmtt2mmmmm1tt1m0m33mm2m3mmmm0tt3m0m23mmmmmt3t2m1mm3tmm2m1tmm0mtm2m1mm2tm32m1m0tmmmm1t0m3mm30tmmtm1m0m3mm21m0tmmm1tmm0mtm1m3m2mm0tm3m20mtm0m32mmmmt3m2m1m0mm23t3mm3m2m1m0mmm1t3mm31mm2m1mm0tm3mmt2m1mm3tm3mm2m1tm2mm0mtm02mmm3ttt3m2mt1m0m3m2m1mm0mmmmm2ttt32m1mt0mmmmmmm1ttt3t1m0m1m20mmm1mm20mmt1m0m31mm2m1mmt1mmmmmm0ttt30m0mt2mmm0m2t32mm0mmmmmmmrt0mtq2;mmmmt3m2m1mt0mt3m2mt1m0m2mm1mm1mm0mt3mmm2m1mmt2m1mm3m0mmtt3tmm2m1mm3t3mm3m1mm2tm32mmm1tm1mm0tm3mmmt3t3m2m1mmtt3m2mmmm02t31mmmtt3m0mmmm1t3m2mmtt3mmmmtmtmmt2mmm3tmm02m1mmtmtmmttt3t3mm3mm23mm1tmm0mm3t3mm2mm02tmm1mmtmmt3tm2mm23mm1m0m3mm3m02mmtmmtt23mm1m0m3mm3m2m1m0mm3tmm2tmm1tmm0mtm3mmrttttmtt3mm300mmm2mmt30m3mm20mm10mmmt23tmm0mm0mm3m2mmtt3mm3mmt3mm3m2mmtt3tm0tmm3mm20mm1tm0mm0mmt230m2mm0m3mm10m3mm0mm3m2m1mmt3tmm20mm10mm0mm30mm20mm10mmtmmttt30mm20mm10mm0mm30mm20mm1mmt30mm20mm10mmm30mm2m1mmtt30mm20mm1mm3m2m1mm3t0mmm2tmm1tmmtmmttttmtm3mtm0mmtt3mm3m2mmt3m1mm3m12mmmttt23mm1mm1230tmm3mm0mm0mm0mmt30mtm3mm20mm10mmm3m2mmt30mm120mmmm3t0mmm2t0mmm10mmtmmttt230mm0mm10mm0mm3m2mmt30mm2m1mm30mm2m1mmt3t0mmmt2m1mm2mm3tmm20mm1tmmmtttttttttt2m1q3;0mq4;12m0mm0m02mmm12m0mm0m1mm02m1mmm1mm1mmmmtt2m1mmm2mmtt2m1mm2mmt2mm2mmttt2mm2mm2m1mmt2m1mm2mmrttttttmmmtmmtt2m1mm20tmm2mm10tmmm0tmmmt2t0m12mmm0mm1t0m21m0mmm0mmt0m2mm0mm20mm10mmmtt10t2mm2mm22mmtmm0tmmm20tmt2mmm2mm10tmmtmm0mmt2t0m2mm0mm10tmmtm2mmt0mm0mm20mtmm10mt2mm2mm0mtmmttt20mtmm10mtmm0mm20m2mm10mtmm0mm2t0mtmm0mmt10mm0mm10mm0mmt20mtmm1t0mm0mm0mm20mm1tmmtmmtttttttt2mmmmmmmtt2mm2tm0m2mm10mm0mmtt20m2mm10m210mmmm0mm2m1mm12mmmtt120mm0mmm2t0mm0tmmm10mtmmtmmtt20m2mm10mm0mm2m1mm20mm10mmmttt20mm10mm0mm120mm0mmm12t0mm0mmt0mm0mmtmmt20mm1tmmtmm20mm10mm0mmttttmtt1tmmm1mm1mmttm1mmt01mmm01mmmttt01tmmmtmm1mm1m0tmmmt1tmm0mm1mmttt1mm0mmt1mm0mmt1mmt1mmm"
theorem cC221 : scC22.run [] [qC221, qC222, qC223, qC224, qC225] tC221 nC221 = true := by decide +kernel

noncomputable def tC222 : Tr := srch% scC22 nC222 "rstttttm02mmm0t2m1mm2t0mm0mt2mmmt10mmm1mtmmtmtm2mmt0t20mm10mm0mm202tmmtmm2mm1t0mm0mm0tm2mmtmmt2tmm1tmmmt22mm1m0mtmm22mm1m02mmm0t202mm2tmm10mtmmm10tmmt2mm2mm0m2mm20t2mm20mm1m0mm2m1mm10tmmtm12mm2mm02mmmt2t20mm1m0mmm01mtmmt1mmmt2m12mm0mm12m1mm0mmp0;tt0t20tmm12tmmtmmm10tmmt12m0mmmtt1mmmm0m2mtmm20t2mmm2mtmm10tmmtmm0tmm2mmt2t2m1mm2m1mm1t12mm2mm21mm1m0mm0t2mmtm0mmt2m1mm2m0mtm2mmt22m1mm11mm00m2mmtt2m1m0mt2mmm1mm2m1mm22m1m0mm121mm1mm00m2mm2tmm01mmm0t20tmmt2mm2mm10mtmm02mm12mmm20m2tmm1mm10mtmm0mtmmt22m1mm1tmm0tmmt2m1mt0mmm2m1m0mm12t2mm2m1mmtm1mmt0mt2m1mmm0mmt0t20mt2mmm10mtmm0mtmm20mm10mm0mmt02t0mmm1t2mmmtmmtmm22mm1tmm0mtmm020tmmt2mmm10tmmtmm0mtmmt2tmm1m0mm2m1m0mmtttt0tttmmmmm0mm0t202mmm1tm0m2mmmt20mtm2mm10m2m10tmm2m102mtmmmmmm20mm10mmmtmt2m0mm2t2m1m0mm2m0m2mm1t2tm1m0mmm21m0mtmtt21mmmmm1m0mtmtt2mmmm00tmm1tm22mtmtt1mmmmtmttmmmtm0m2mmttm2mm2t2m0mm2m12m1m0mm0tm2m1m0mm2m1m0mm1t1mm12tm2mtmmm2012mmmtm21mm1mm0mm0tm02mm21mmmtm2tm2mtm1mm1mmtt020tmmm1tm0mmmt2m1m0mst0mtmm0mmtt0m0tt0m313mmm2mmtt0mt3m2mmmmmmt3t3mm3m2m1m0mm12t2m3mm32m1m0mtmmmtm31m0mm2m1mm0t1mm30tmtmmtm3m2mm120mmmmt3mm3m2tm3mm1m0mm3tt3m1m0mmmm2tt31m0mmmmm1tt31m0m0m3mm1m20mm0m3mmmm0tt30m3m1m0mtm3mm20m2mm10m30m1mtm3mmmmmmt3t3m2tmm1m0mm3m2m01tmttt3mmmmmt3m1mmttt3mmmmmt3mm3m1m0tmmtm3mm12t32m1m0mm0mm302m1mtmttt3mmmmmt32mm2mm32m0mmm2mmt301mmm21mmm31tmttmmm0t31mm2mmttt3mmmmmtm31m0tmmm21m0mm1m0tmmm21m0tmttmmmt23mmm32m1m0mmm1tmm0tmmtm31mm2mm0t3m12mmm30t3m2mmttt3m1mmmmmt3mm30mm20mm1m0mm20tmttt32mmmmmmtm32m10mmm2m1mm10mtm31mm2mmmt3m2m1mm3t3mm3tm3mm1m0mtm3mm2tm32mmm1tm31mm2m1mm0tm3mmt3mm3tm3mm1m0mm3tt3m1m0m3m2m1m0mt3m2m1mmmmm2tt32m1m0m32m1m0mtmttmmm2m1m0mm2m1m0mmmmsmtt0mtq0;mmmmt0mt0mtt3m2m1m0mtt3m1mmmmmmmmmm2m0mm0201mmm1t0mm0mmtmmt1mm2m0mm0t201mmt2mm2m1mm1t0mm0m2mm0mtmm20tmmtm2mm10tmmt12mmm2m1mmt0mm0mmtt2m1mm22m1mm1m0mm2tt2mm2mm2m1mm1t0mm1mm0t0mm2mmt0mm0mmtt0t20mt2mmtmm10m12mmm0mtmm20tmmm10m2mm0mmt2t2mm2mm01t2mm1mmt2mmmt2mm2m1mmt022mm1m2mmttt2m1mm2mm1mm2m0mm22m0mm012mm0m2mm2m1mm0t20mtmm10mtmm0mm20m2mm10mm0mmt2tm0mm1m0mtt2m1mm2mm2m1mm20tmmm1mt0mt0mmm0mm0tt20mtmm10mm0mm120mm0mm0mm2t0mm0mm10mtmmt0mm0mmtt2t2mmm1tmm0tmmtmm2m1m0mmt02m1mmm2m1m0mmtttttmtm0mmtt1mmm1tmmtm0mmtt1tm1mm0t01mtm1mmmt01m0m1mmmmt0mmm1m0mmt1tm01mmm0mmt1tt1mmmm0mm10mmmtt1ttmmt1mmm0ttmmtmmtmtmm1tmm0tmmmt1tm1mm0tmmtmm1tt1m0mmmm0tmmtmmttt1m0mm1m0mm1m0mmt1m0mm1m0mmp1;trrttttmmt2mm21m0tmmtmttmmm1mtm0mmt2tt1mm1m0mm1tmm02mmmt1mm1mm2t1tmm0t2mmmt21mmm20tmmmmt1m0mt21mmmm1m02mmm1tt20mmmm2tm1mmmt0mtmmt0m2mm0mmtt2t1m0t2mmmt2mm2m1mm1tmm0t2mmm2t1mmmtm1mm1tt1m2mm2m1mmt2m1m0mmmt0tm2mm21mmm0t20mmmmt21mm1mm2m1mm2t1m0m21tmmmt1mm1m0mmt12mm0mtttt1m0mmmmmm12mm02mmm1tmm0tmmt21mtm0m2mm1tmm0mtm2mmttttt21m0mm1m0mmmmmmmt21t2mm2mm0t20mmm21mmmt20mmm201mmm1mm1t2m1mm1mm0t2mmmt2mm2mm21t2mm2mm0t0mm20mmmt21m0mm1m0mm21mm1mm01t2mm2mmtmmt21mm1mm21mm0mmttttmmmtt21mmm21mm10mmm20ttt1mmmm1mmttmmtt2mmmmt1tt2mmmm0tmmtm21m0mm1m0mmtt1m0m21mmm0mm1m0mmttt21mm1m0mm201mmm1m0mm21tm2m0mm0mtmm1tmm0tmmtmmt201t1mmmtmmtm2mm1t21mm0mm2mm0tmmtmm21tmm0tmmt21mm0mm2mmt12mm0m2m1mm01mm2mmttttmtmmtt1mm1mm1tm0mm0tmmmttt1010mmmm0m1mm10mm0mm10mmmt01tmmm1tmmtmm101tmmm1mm01mmmtt1t01mtmmtm1mmt0mtmmmt01tmmtmmtmmt0tmmmm10tmmtmm0tmmtmmt10tmm1tmmm0tmmm10mm0mmtttmtt1m0tmmm10tmmm0tt1m0mmmm0tmtmmtm1mt1mmmttt10m1m0mm0mt1m0mm10m1mmm10m1mm0mm10mmm10mmmtt1mm1mm1t0tm1mmtmm0tm1mm10mmmt0tm1mmtmm0t1m0m1mm1m0mmtmmtt1t0t1tmmmmt0mm10mm0mm01tmmmt10mm0mtm1mm10mm0mmt0tt1mmmmt10mm0tmmm10tmmt1mm1m0mtmm0tmtmmtm1m0m1mm0tmm1t0mtm1m0mmtttttt0mmmmmmmmt0mt10mtttmmmm0mt1m0mm10mmm0m11mt0mmmt1tmm0mttmmmmtttttt0m10mmmmmmmmm1t01mm1tmmm0m10mmmt0m1mm0m1tmmmt10t1mm1mmt1mm1mmt01mm1mm01mtmm1mm10tmmt10mmm10mmm0tmmt1mm1mmtttm0mtm0tmtm0tm0mtmtmm0t0mmrmmmmmttrttm1mm10tmt1mmmmmttmm1mmt00mmmm0t00mttm0mmtmmtm0tm0mmm0t00mmmrt0mt0mmmm0mmm00tmtmtm0t0tm0tm0rmmmrmmmmmrmmmtm0tm0t0rmmmmrmmmtm0rmmmmmmmtt0t0mmmmmmtt0tttr0mmmmmmmm0mm00tmtmmmtmmttt00tmmttmmmtm00mmm0t0mm0tm00t0tmmmmmmm0tmmm0mmt0tmmtmm0mmttt0t0t0mm0mmtm0mm0mm0t0mm0mmttm0mm0mm00mm0tmmttmt0mmmm0t0mm0mmtmmt0t0mmtmmtmm0mm"
theorem cC222 : scC22.run [nC220, nC221] [qC220] tC222 nC222 = true := by decide +kernel

noncomputable def tC223 : Tr := srch% scC22 nC223 "tttmtt1tm1tmmmm11mt0tmmtm01mtmmm0mt1m0mtmmmt01tm10mmmmm101mt0tmmtm1m0mm0mt1m0m1mtmmmt01tm0mmtm1mmm10mt10mmm0m1mm001mttm10mmmt1m0mmmt11tmmmm1mtm10mmmtm1010mmmmm0t01tm10mm0mmtm1m0t01mt1m01mtm01tm0ummmmt0ummmm0ummmummmmm101mtm01tm0ummmmt0ummmm0ummmummmmm0t10t1m0ummmm01ummmummm1mummmm0ummm1tm0ummmmt0ummmm0ummmummmummm1mtm0t1m0ummmm10ummmm0ummmummmmm10t1m01mtm01tm0ummmmt0ummmm0ummmummmmm10tm1m01m0tmummmmmm010t1mtm0ummmummm10tummmummmtmummmummmtm10tmummmm0tummmummmtmummmummmtm1m010tmummmm0tummmummmtmummmmm0ummmt1m01mtm01tm0ummmmt0ummmm0ummmummmmm10tm1m010tmummmm0tummmummmtmummmmm010t10tmummmm0tummmummmtmummmummmtm10tmummmm0tummmummmtmummmummmtm1m010tmummmm0tummmummmtmummmmm1tm1mmmumtq0;mmtm01tm10t1010mmmmm10t1m0mmmtm1mm010tmmmmmm0t1m00tm1m1mmmm011m0tm1m0tmt1m0ummmm10ummmm0ummmummmmm10ttm1m010tmummmm0tummmummmtmummmm10t10tmummmm0tummmummmtmummmummmtm10tmummmm0tummmummmtmummmummmtm1mtm010tmummmm0tummmummmtmummmm0ummmttm1mm10t10tmummmm0tummmummmtmummmummmtm1tm0ummmm0tummmummmtmummm0t0tm1ummmummmmummmtm10tmummmmm1m0tm1m1mmmm0tm110tmt1010tm10tummmummmtmummm0tmummmmmmmm101ummm0ummmtm1t0ummmm0ummmummm0tummmummmm10tm10tummmummmtmummm0tmummmmmm010t10tmummmmm10ummmtummmummm0tummmummmtmummmtm10tmummmmm0tm10tmummmmmmmmmmmmt1t1m0mm0tmm1mmt1010tmmm0ttmmmtmtmm1m0tt1m0mt0m1mmmmmtt10m10mmm0tm10mmmm10m1mt0mmm0t1m0mmmtm10mmm1m0mt1m0mtmmm0umtq1;mmumtq2;mmumtq3;mm1tt0m1mmmmttmmmttm1mmt1mm1tm01mmm0mmttt11t0mmm0mtmm01mmtm1mm1t1m0mm010mmmtm1mmt011mtmmm1mt0mm10mm0mm010m1mmt0m11mtm0mmmt10m1m0mm0m10mtmmmm1tm01mmm1tm0mm0ttmmt1mmmmt11m0mt1mtm0mmt1m0mmm10mt0tmtmm1tmmttm1m0mm0m1m1mtmt0mmmt10m0mm0m1tmtmmmm0mtt101mmtmm0mm10mt01mtm0mm110mmmm1tt0m10m1mm0mmmm0t0m1mmmt10mmm10m1m0mtm1m0mm01t0mtmmm0t1mtm0mmmtmt10m1mm0tm1mmm1m01m0mtummmummmt10ummmmm10mummm0ummmummmtm101mtm0m1mtm0mmtm10tmmmm0tm10tm10mummm0ummmmmmm0tmmtm10tmtmmtm0tm110t10mtm0mmm10mt10mummm0mummm1m0mummm0mtm10mummmmtm101t0ummmm0ummmummmtm0ummmummmtm10ummmmm0tm01ummmummmmm0mmmmmt10m1m0m1mtt0t1m0m1m0mtt10mummm0ummmummm1m0ummmummmt1m0mummmmmt10t1m0mt1m0mummmmm10m1mttm0mummmt0mummmm0tt10mmm10mummm0ummmummm1m0mtummmummmttm10ummmmmt10ummmummm0ummmummm10mummmummm0t101m0mtummmummmt10ummmummm0ummmm10mummm0ummmummm0t10ummmummm0ummmmummmtm10ummmummm0ummmm10mt10mummm0ummmummm1m0ummmummmummmt10tm01ummmummmmmm10ummmt10ummmmm1ummm0ummmummm0t01ummmummmmummmtm10ummmmm10m1m0mtt10mummm0ummmummm1m0ummmummm1m0mtummmummm0t10mt1m0mummmm01mt0ummmummm0mummmummm1m0t1m0mummmmt10mummmummm10mummm0ummmummmummm0m1mt0t1m0m1m0mtummmummmm1t0t1m0mummmmt10mummmummm10mummm0ummmummm0m1mt0ummmummm0mummmummm0m1mt01m0mtummmummmtummm10mummmummm0mt10mummm0ummmummm1m0mummmt0mt1m0mt1m0mt1m0mummmmmmm0mummmm11m0mm0tmmmt1t0mm01mmmt1mm0mm1t1m0mm1tmm0mmt0mm0mm"
theorem cC223 : scC22.run [] [qC2223, qC2224, qC2225, qC2226] tC223 nC223 = true := by decide +kernel

end AK
