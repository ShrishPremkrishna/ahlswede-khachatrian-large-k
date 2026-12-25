import Cert.TC140

/-! # The search tree of box C14, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC140 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmAECDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDADEmBCAAmEmCmmAEmCmmmmmmmmmmmEAECDBAEDCBEAAmCDAmmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC140a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "EmEmm")
noncomputable def fC140b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC140c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC140d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC140e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC140 : qC140.run scC14 [] aC140 [fC140a, fC140b, fC140c, fC140d, fC140e] = true := by decide +kernel

noncomputable def aC141 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEAmmmmmmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmEmCmmAEmCmmmmmmmmmmmEAECDBAECDBEAAmCDAmmmmACmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC141a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC141b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC141c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC141d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC141e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC141 : qC141.run scC14 [] aC141 [fC141a, fC141b, fC141c, fC141d, fC141e] = true := by decide +kernel

noncomputable def aC142 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDAmmmmmmmmmmCmCCCCmmmmmmmBCDmDCmABDCmABDCmAAmDmmDmmmmmmmmmCDDmEmEABCDmEABCDmEAAmDmCmmADmCmmmmmmmmmmmmDEEmADCEmBACDEmBCAAmDmmmmmmmmmmmmEADCEBADCEBDAAmCEAmmmmACmmmAmAmmmmmmADCmmmmmmmmBmCmDmmmmmm"
noncomputable def fC142a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "DmDmm")
noncomputable def fC142b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC142c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC142d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC142e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC142 : qC142.run scC14 [] aC142 [fC142a, fC142b, fC142c, fC142d, fC142e] = true := by decide +kernel

noncomputable def aC143 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmCmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEAmmmmAEmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC143a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC143b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC143c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC143d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC143e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC143 : qC143.run scC14 [] aC143 [fC143a, fC143b, fC143c, fC143d, fC143e] = true := by decide +kernel

noncomputable def aC144 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEADCmBEABDCmEAAmCmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEAmmmmADmmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC144a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC144b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC144c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC144d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC144e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC144 : qC144.run scC14 [] aC144 [fC144a, fC144b, fC144c, fC144d, fC144e] = true := by decide +kernel

noncomputable def aC145 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC145a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC145b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC145 : qC145.run scC14 [] aC145 [fC145a, fC145b] = true := by decide +kernel

noncomputable def aC146 : Tr := tieT% scC14 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC146a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "m")
noncomputable def fC146b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC146c : Tr × Tr := (tieT% scC14 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC14 3 6 "m")
theorem rC146 : qC146.run scC14 [qC145] aC146 [fC146a, fC146b, fC146c] = true := by decide +kernel

noncomputable def aC147 : Tr := tieT% scC14 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCAmmmACmmmCAmBmmmCBAmCmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC147a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "BmBmm")
noncomputable def fC147b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC147c : Tr × Tr := (tieT% scC14 3 5 "m", tieT% scC14 3 6 "m")
theorem rC147 : qC147.run scC14 [] aC147 [fC147a, fC147b, fC147c] = true := by decide +kernel

noncomputable def aC148 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmAmCmCCCCmmmmmCmCCCCmmmmmmmBCEmECmABECmABECmAAmEmmEmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmEmmmAmmmmmmmmmmmDEEmABCEmDABCEmDAAmEmCmmAEmDmmmmmmmmmmmEAECDBAECDBEAAmCDAmBmmmmADBmmmmAmAmmmmmmAECmmmmmmmmBmCmEmmmmmm"
noncomputable def fC148a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC148b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC148c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC148d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC148e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC148 : qC148.run scC14 [] aC148 [fC148a, fC148b, fC148c, fC148d, fC148e] = true := by decide +kernel

noncomputable def aC149 : Tr := tieT% scC14 5 0 "AmBmBCmCDmDEmEACEBDACEBDCEAAmmmmmmmmmmmmmmmmmmm"
noncomputable def fC149a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "m")
noncomputable def fC149b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC149c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC149d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC149e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC149 : qC149.run scC14 [] aC149 [fC149a, fC149b, fC149c, fC149d, fC149e] = true := by decide +kernel

noncomputable def aC1410 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1410a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1410b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1410c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1410d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1410e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1410 : qC1410.run scC14 [] aC1410 [fC1410a, fC1410b, fC1410c, fC1410d, fC1410e] = true := by decide +kernel

noncomputable def aC1411 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmABDCmABDCmAAmDmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1411a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1411b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1411c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1411d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1411e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1411 : qC1411.run scC14 [] aC1411 [fC1411a, fC1411b, fC1411c, fC1411d, fC1411e] = true := by decide +kernel

noncomputable def aC1412 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmEDmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1412a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1412b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1412c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1412d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1412e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1412 : qC1412.run scC14 [] aC1412 [fC1412a, fC1412b, fC1412c, fC1412d, fC1412e] = true := by decide +kernel

noncomputable def aC1413 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1413a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1413b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1413c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1413d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1413e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1413 : qC1413.run scC14 [] aC1413 [fC1413a, fC1413b, fC1413c, fC1413d, fC1413e] = true := by decide +kernel

noncomputable def aC1414 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1414a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC1414b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC1414 : qC1414.run scC14 [] aC1414 [fC1414a, fC1414b] = true := by decide +kernel

noncomputable def aC1415 : Tr := tieT% scC14 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1415a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "m")
noncomputable def fC1415b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC1415c : Tr × Tr := (tieT% scC14 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC14 3 6 "m")
theorem rC1415 : qC1415.run scC14 [qC1414] aC1415 [fC1415a, fC1415b, fC1415c] = true := by decide +kernel

noncomputable def aC1416 : Tr := tieT% scC14 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCAmmmACmmmCAmBmmmCBAmCmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1416a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "BmBmm")
noncomputable def fC1416b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC1416c : Tr × Tr := (tieT% scC14 3 5 "m", tieT% scC14 3 6 "m")
theorem rC1416 : qC1416.run scC14 [] aC1416 [fC1416a, fC1416b, fC1416c] = true := by decide +kernel

noncomputable def aC1417 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEADCmBEAAmmmmmmmmmmmmmCDDmABCDmACDmBAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1417a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1417b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1417c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1417d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1417e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1417 : qC1417.run scC14 [] aC1417 [fC1417a, fC1417b, fC1417c, fC1417d, fC1417e] = true := by decide +kernel

noncomputable def aC1418 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEADCmBEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1418a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1418b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1418c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1418d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1418e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1418 : qC1418.run scC14 [] aC1418 [fC1418a, fC1418b, fC1418c, fC1418d, fC1418e] = true := by decide +kernel

noncomputable def aC1419 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmADCmBABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1419a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1419b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1419c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1419d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1419e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1419 : qC1419.run scC14 [] aC1419 [fC1419a, fC1419b, fC1419c, fC1419d, fC1419e] = true := by decide +kernel

noncomputable def aC1420 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmADCmBABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmADCEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1420a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1420b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1420c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1420d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1420e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1420 : qC1420.run scC14 [] aC1420 [fC1420a, fC1420b, fC1420c, fC1420d, fC1420e] = true := by decide +kernel

noncomputable def aC1421 : Tr := tieT% scC14 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmCmBmABAmmmBmmmm"
noncomputable def fC1421a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "BmBmm")
noncomputable def fC1421b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC1421c : Tr × Tr := (tieT% scC14 3 5 "m", tieT% scC14 3 6 "m")
theorem rC1421 : qC1421.run scC14 [] aC1421 [fC1421a, fC1421b, fC1421c] = true := by decide +kernel

noncomputable def aC1422 : Tr := tieT% scC14 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCACBBAAmAmCmmCmmAAmCmmACmmmBAmmmBCAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1422a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "BmBmm")
noncomputable def fC1422b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC1422c : Tr × Tr := (tieT% scC14 3 5 "m", tieT% scC14 3 6 "m")
theorem rC1422 : qC1422.run scC14 [] aC1422 [fC1422a, fC1422b, fC1422c] = true := by decide +kernel

noncomputable def aC1423 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCEmECmAECmBABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmADEmBCABCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1423a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1423b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1423c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1423d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1423e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1423 : qC1423.run scC14 [] aC1423 [fC1423a, fC1423b, fC1423c, fC1423d, fC1423e] = true := by decide +kernel

noncomputable def aC1424 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCEmECmAECmBABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmADEmBCABCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1424a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1424b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1424c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1424d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1424e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1424 : qC1424.run scC14 [] aC1424 [fC1424a, fC1424b, fC1424c, fC1424d, fC1424e] = true := by decide +kernel

noncomputable def aC1425 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1425a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC1425b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC1425 : qC1425.run scC14 [] aC1425 [fC1425a, fC1425b] = true := by decide +kernel

noncomputable def aC1426 : Tr := tieT% scC14 3 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1426a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "m")
noncomputable def fC1426b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC1426c : Tr × Tr := (tieT% scC14 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC14 3 6 "m")
theorem rC1426 : qC1426.run scC14 [qC1425] aC1426 [fC1426a, fC1426b, fC1426c] = true := by decide +kernel

noncomputable def aC1427 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEABDCmEABDCmEAAmCmDmmmmmmmmmmmmmCDDmABCDmABCDmAAmCmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmADmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1427a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1427b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1427c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1427d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1427e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1427 : qC1427.run scC14 [] aC1427 [fC1427a, fC1427b, fC1427c, fC1427d, fC1427e] = true := by decide +kernel

noncomputable def aC1428 : Tr := tieT% scC14 3 0 "Amm"
noncomputable def fC1428a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "m")
noncomputable def fC1428b : Tr × Tr := (tieT% scC14 3 3 "Amm", tieT% scC14 3 4 "m")
noncomputable def fC1428c : Tr × Tr := (tieT% scC14 3 5 "Amm", tieT% scC14 3 6 "m")
theorem rC1428 : qC1428.run scC14 [] aC1428 [fC1428a, fC1428b, fC1428c] = true := by decide +kernel

noncomputable def aC1429 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC1429a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC1429b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC1429 : qC1429.run scC14 [] aC1429 [fC1429a, fC1429b] = true := by decide +kernel

noncomputable def aC1430 : Tr := tieT% scC14 2 0 "Amm"
noncomputable def fC1430a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC1430b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC1430 : qC1430.run scC14 [] aC1430 [fC1430a, fC1430b] = true := by decide +kernel

noncomputable def aC1431 : Tr := tieT% scC14 2 0 "Amm"
noncomputable def fC1431a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC1431b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC1431 : qC1431.run scC14 [] aC1431 [fC1431a, fC1431b] = true := by decide +kernel

noncomputable def aC1432 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1432a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1432 : qC1432.run scC14 [] aC1432 [fC1432a] = true := by decide +kernel

noncomputable def aC1433 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1433a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1433 : qC1433.run scC14 [] aC1433 [fC1433a] = true := by decide +kernel

noncomputable def aC1434 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1434a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1434 : qC1434.run scC14 [] aC1434 [fC1434a] = true := by decide +kernel

noncomputable def aC1435 : Tr := tieT% scC14 1 0 "AmAAsAAtmAmmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC1435a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1435 : qC1435.run scC14 [qC1432, qC1433, qC1434] aC1435 [fC1435a] = true := by decide +kernel

noncomputable def aC1436 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1436a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1436 : qC1436.run scC14 [] aC1436 [fC1436a] = true := by decide +kernel

noncomputable def aC1437 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1437a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1437 : qC1437.run scC14 [] aC1437 [fC1437a] = true := by decide +kernel

noncomputable def aC1438 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1438a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1438 : qC1438.run scC14 [] aC1438 [fC1438a] = true := by decide +kernel

noncomputable def aC1439 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1439a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1439 : qC1439.run scC14 [] aC1439 [fC1439a] = true := by decide +kernel

noncomputable def aC1440 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1440a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1440 : qC1440.run scC14 [] aC1440 [fC1440a] = true := by decide +kernel

noncomputable def aC1441 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1441a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1441 : qC1441.run scC14 [] aC1441 [fC1441a] = true := by decide +kernel

noncomputable def aC1442 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1442a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1442 : qC1442.run scC14 [] aC1442 [fC1442a] = true := by decide +kernel

noncomputable def aC1443 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1443a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1443 : qC1443.run scC14 [] aC1443 [fC1443a] = true := by decide +kernel

noncomputable def aC1444 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1444a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1444 : qC1444.run scC14 [] aC1444 [fC1444a] = true := by decide +kernel

noncomputable def aC1445 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1445a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1445 : qC1445.run scC14 [] aC1445 [fC1445a] = true := by decide +kernel

noncomputable def aC1446 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1446a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1446 : qC1446.run scC14 [] aC1446 [fC1446a] = true := by decide +kernel

noncomputable def aC1447 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1447a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1447 : qC1447.run scC14 [] aC1447 [fC1447a] = true := by decide +kernel

noncomputable def aC1448 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1448a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1448 : qC1448.run scC14 [] aC1448 [fC1448a] = true := by decide +kernel

noncomputable def aC1449 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1449a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1449 : qC1449.run scC14 [] aC1449 [fC1449a] = true := by decide +kernel

noncomputable def aC1450 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1450a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1450 : qC1450.run scC14 [] aC1450 [fC1450a] = true := by decide +kernel

noncomputable def aC1451 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1451a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1451 : qC1451.run scC14 [] aC1451 [fC1451a] = true := by decide +kernel

noncomputable def aC1452 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1452a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1452 : qC1452.run scC14 [] aC1452 [fC1452a] = true := by decide +kernel

noncomputable def aC1453 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1453a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1453 : qC1453.run scC14 [] aC1453 [fC1453a] = true := by decide +kernel

noncomputable def aC1454 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1454a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1454 : qC1454.run scC14 [] aC1454 [fC1454a] = true := by decide +kernel

noncomputable def aC1455 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1455a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1455 : qC1455.run scC14 [] aC1455 [fC1455a] = true := by decide +kernel

noncomputable def aC1456 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1456a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1456 : qC1456.run scC14 [] aC1456 [fC1456a] = true := by decide +kernel

noncomputable def aC1457 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1457a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1457 : qC1457.run scC14 [] aC1457 [fC1457a] = true := by decide +kernel

noncomputable def aC1458 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1458a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1458 : qC1458.run scC14 [] aC1458 [fC1458a] = true := by decide +kernel

noncomputable def aC1459 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1459a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1459 : qC1459.run scC14 [] aC1459 [fC1459a] = true := by decide +kernel

noncomputable def aC1460 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1460a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1460 : qC1460.run scC14 [] aC1460 [fC1460a] = true := by decide +kernel

noncomputable def aC1461 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1461a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1461 : qC1461.run scC14 [] aC1461 [fC1461a] = true := by decide +kernel

noncomputable def aC1462 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1462a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1462 : qC1462.run scC14 [] aC1462 [fC1462a] = true := by decide +kernel

noncomputable def aC1463 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1463a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1463 : qC1463.run scC14 [] aC1463 [fC1463a] = true := by decide +kernel

noncomputable def aC1464 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1464a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1464 : qC1464.run scC14 [] aC1464 [fC1464a] = true := by decide +kernel

noncomputable def aC1465 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1465a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1465 : qC1465.run scC14 [] aC1465 [fC1465a] = true := by decide +kernel

noncomputable def aC1466 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1466a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1466 : qC1466.run scC14 [] aC1466 [fC1466a] = true := by decide +kernel

noncomputable def aC1467 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1467a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1467 : qC1467.run scC14 [] aC1467 [fC1467a] = true := by decide +kernel

noncomputable def aC1468 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1468a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1468 : qC1468.run scC14 [] aC1468 [fC1468a] = true := by decide +kernel

noncomputable def aC1469 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1469a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1469 : qC1469.run scC14 [] aC1469 [fC1469a] = true := by decide +kernel

noncomputable def aC1470 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1470a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1470 : qC1470.run scC14 [] aC1470 [fC1470a] = true := by decide +kernel

noncomputable def aC1471 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1471a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1471 : qC1471.run scC14 [] aC1471 [fC1471a] = true := by decide +kernel

noncomputable def aC1472 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1472a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1472 : qC1472.run scC14 [] aC1472 [fC1472a] = true := by decide +kernel

noncomputable def aC1473 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1473a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1473 : qC1473.run scC14 [] aC1473 [fC1473a] = true := by decide +kernel

noncomputable def aC1474 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1474a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1474 : qC1474.run scC14 [] aC1474 [fC1474a] = true := by decide +kernel

noncomputable def aC1475 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1475a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1475 : qC1475.run scC14 [] aC1475 [fC1475a] = true := by decide +kernel

noncomputable def aC1476 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1476a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1476 : qC1476.run scC14 [] aC1476 [fC1476a] = true := by decide +kernel

noncomputable def aC1477 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1477a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1477 : qC1477.run scC14 [] aC1477 [fC1477a] = true := by decide +kernel

noncomputable def aC1478 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1478a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1478 : qC1478.run scC14 [] aC1478 [fC1478a] = true := by decide +kernel

noncomputable def aC1479 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1479a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1479 : qC1479.run scC14 [] aC1479 [fC1479a] = true := by decide +kernel

noncomputable def aC1480 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1480a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1480 : qC1480.run scC14 [] aC1480 [fC1480a] = true := by decide +kernel

noncomputable def aC1481 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1481a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1481 : qC1481.run scC14 [] aC1481 [fC1481a] = true := by decide +kernel

noncomputable def aC1482 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1482a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1482 : qC1482.run scC14 [] aC1482 [fC1482a] = true := by decide +kernel

noncomputable def aC1483 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1483a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1483 : qC1483.run scC14 [] aC1483 [fC1483a] = true := by decide +kernel

noncomputable def aC1484 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCEmECmABECmABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmDmEmmmmmm"
noncomputable def fC1484a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1484b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1484c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1484d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1484e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1484 : qC1484.run scC14 [] aC1484 [fC1484a, fC1484b, fC1484c, fC1484d, fC1484e] = true := by decide +kernel

noncomputable def aC1485 : Tr := tieT% scC14 5 0 "Amm"
noncomputable def fC1485a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "m")
noncomputable def fC1485b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1485c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1485d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1485e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1485 : qC1485.run scC14 [] aC1485 [fC1485a, fC1485b, fC1485c, fC1485d, fC1485e] = true := by decide +kernel

noncomputable def aC1486 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCEmECmABECmABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1486a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1486b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1486c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1486d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1486e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1486 : qC1486.run scC14 [] aC1486 [fC1486a, fC1486b, fC1486c, fC1486d, fC1486e] = true := by decide +kernel

noncomputable def aC1487 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBECmCEmDmDABCEmDABCEmDAAmmmmmmmmmmmmmECCmABECmABECmAAmmmmmmmmmCDDmACEDmBACEDmBCAAmmmmmmmmmmmmDAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1487a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1487b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1487c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1487d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1487e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1487 : qC1487.run scC14 [] aC1487 [fC1487a, fC1487b, fC1487c, fC1487d, fC1487e] = true := by decide +kernel

noncomputable def aC1488 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1488a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1488b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1488c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1488d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1488e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1488 : qC1488.run scC14 [] aC1488 [fC1488a, fC1488b, fC1488c, fC1488d, fC1488e] = true := by decide +kernel

noncomputable def aC1489 : Tr := tieT% scC14 5 0 "Amm"
noncomputable def fC1489a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "m")
noncomputable def fC1489b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1489c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1489d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1489e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1489 : qC1489.run scC14 [] aC1489 [fC1489a, fC1489b, fC1489c, fC1489d, fC1489e] = true := by decide +kernel

noncomputable def aC1490 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1490a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1490b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1490c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1490d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1490e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1490 : qC1490.run scC14 [] aC1490 [fC1490a, fC1490b, fC1490c, fC1490d, fC1490e] = true := by decide +kernel

noncomputable def aC1491 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmDmCmmmmmm"
noncomputable def fC1491a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1491b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1491c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1491d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1491e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1491 : qC1491.run scC14 [] aC1491 [fC1491a, fC1491b, fC1491c, fC1491d, fC1491e] = true := by decide +kernel

noncomputable def aC1492 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmADCEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1492a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1492b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1492c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1492d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1492e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1492 : qC1492.run scC14 [] aC1492 [fC1492a, fC1492b, fC1492c, fC1492d, fC1492e] = true := by decide +kernel

noncomputable def aC1493 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmEDmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1493a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1493b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1493c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1493d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1493e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1493 : qC1493.run scC14 [] aC1493 [fC1493a, fC1493b, fC1493c, fC1493d, fC1493e] = true := by decide +kernel

noncomputable def aC1494 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1494a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC1494b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC1494 : qC1494.run scC14 [] aC1494 [fC1494a, fC1494b] = true := by decide +kernel

noncomputable def aC1495 : Tr := tieT% scC14 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC1495a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "BmBmm")
noncomputable def fC1495b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC1495c : Tr × Tr := (tieT% scC14 3 5 "m", tieT% scC14 3 6 "m")
theorem rC1495 : qC1495.run scC14 [] aC1495 [fC1495a, fC1495b, fC1495c] = true := by decide +kernel

noncomputable def aC1496 : Tr := tieT% scC14 1 0 "Amm"
noncomputable def fC1496a : Tr × Tr := (tieT% scC14 1 1 "m", tieT% scC14 1 2 "m")
theorem rC1496 : qC1496.run scC14 [] aC1496 [fC1496a] = true := by decide +kernel

noncomputable def aC1497 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1497a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1497b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1497c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1497d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1497e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1497 : qC1497.run scC14 [] aC1497 [fC1497a, fC1497b, fC1497c, fC1497d, fC1497e] = true := by decide +kernel

noncomputable def aC1498 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1498a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1498b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1498c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1498d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1498e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1498 : qC1498.run scC14 [] aC1498 [fC1498a, fC1498b, fC1498c, fC1498d, fC1498e] = true := by decide +kernel

noncomputable def aC1499 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1499a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC1499b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC1499c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC1499d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC1499e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC1499 : qC1499.run scC14 [] aC1499 [fC1499a, fC1499b, fC1499c, fC1499d, fC1499e] = true := by decide +kernel

noncomputable def aC14100 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmADCmBABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmADCEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC14100a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC14100b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14100c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14100d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14100e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14100 : qC14100.run scC14 [] aC14100 [fC14100a, fC14100b, fC14100c, fC14100d, fC14100e] = true := by decide +kernel

noncomputable def aC14101 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmADCEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC14101a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC14101b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14101c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14101d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14101e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14101 : qC14101.run scC14 [] aC14101 [fC14101a, fC14101b, fC14101c, fC14101d, fC14101e] = true := by decide +kernel

noncomputable def aC14102 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC14102a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC14102b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC14102 : qC14102.run scC14 [] aC14102 [fC14102a, fC14102b] = true := by decide +kernel

noncomputable def aC14103 : Tr := tieT% scC14 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmBmCmABAmmmBmmmm"
noncomputable def fC14103a : Tr × Tr := (tieT% scC14 3 1 "m", tieT% scC14 3 2 "BmBmm")
noncomputable def fC14103b : Tr × Tr := (tieT% scC14 3 3 "m", tieT% scC14 3 4 "m")
noncomputable def fC14103c : Tr × Tr := (tieT% scC14 3 5 "m", tieT% scC14 3 6 "m")
theorem rC14103 : qC14103.run scC14 [] aC14103 [fC14103a, fC14103b, fC14103c] = true := by decide +kernel

noncomputable def aC14104 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCEmECmAECmBABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmEmCmmmmmm"
noncomputable def fC14104a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC14104b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14104c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14104d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14104e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14104 : qC14104.run scC14 [] aC14104 [fC14104a, fC14104b, fC14104c, fC14104d, fC14104e] = true := by decide +kernel

noncomputable def aC14105 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCEmECmAECmBABECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmDCmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC14105a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC14105b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14105c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14105d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14105e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14105 : qC14105.run scC14 [] aC14105 [fC14105a, fC14105b, fC14105c, fC14105d, fC14105e] = true := by decide +kernel

noncomputable def aC14106 : Tr := tieT% scC14 2 0 "Amm"
noncomputable def fC14106a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC14106b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC14106 : qC14106.run scC14 [] aC14106 [fC14106a, fC14106b] = true := by decide +kernel

noncomputable def aC14107 : Tr := tieT% scC14 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC14107a : Tr × Tr := (tieT% scC14 2 1 "m", tieT% scC14 2 2 "m")
noncomputable def fC14107b : Tr × Tr := (tieT% scC14 2 3 "m", tieT% scC14 2 4 "m")
theorem rC14107 : qC14107.run scC14 [] aC14107 [fC14107a, fC14107b] = true := by decide +kernel

noncomputable def aC14108 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC14108a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC14108b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14108c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14108d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14108e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14108 : qC14108.run scC14 [] aC14108 [fC14108a, fC14108b, fC14108c, fC14108d, fC14108e] = true := by decide +kernel

noncomputable def aC14109 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEABDCmEABDCmEAAmmmmmmmmmmmmmCDDmABCDmABCDmAAmmmmmmmmmDEEmACDEmBACEmDBCAAmmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC14109a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "BmBmm")
noncomputable def fC14109b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14109c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14109d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14109e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14109 : qC14109.run scC14 [] aC14109 [fC14109a, fC14109b, fC14109c, fC14109d, fC14109e] = true := by decide +kernel

noncomputable def aC14110 : Tr := tieT% scC14 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmABDCmABDCmAAmmmmmmmmmmCDDmEmEABCDmEABCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBCAAmmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC14110a : Tr × Tr := (tieT% scC14 5 1 "m", tieT% scC14 5 2 "CmCmm")
noncomputable def fC14110b : Tr × Tr := (tieT% scC14 5 3 "m", tieT% scC14 5 4 "m")
noncomputable def fC14110c : Tr × Tr := (tieT% scC14 5 5 "m", tieT% scC14 5 6 "m")
noncomputable def fC14110d : Tr × Tr := (tieT% scC14 5 7 "m", tieT% scC14 5 8 "m")
noncomputable def fC14110e : Tr × Tr := (tieT% scC14 5 9 "m", tieT% scC14 5 10 "m")
theorem rC14110 : qC14110.run scC14 [] aC14110 [fC14110a, fC14110b, fC14110c, fC14110d, fC14110e] = true := by decide +kernel

end AK
