import Cert.TC150

/-! # The search tree of box C15, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC150 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC150a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC150b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC150c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC150d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC150e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC150 : qC150.run scC15 [] aC150 [fC150a, fC150b, fC150c, fC150d, fC150e] = true := by decide +kernel

noncomputable def aC151 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC151a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC151b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC151c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC151d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC151e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC151 : qC151.run scC15 [] aC151 [fC151a, fC151b, fC151c, fC151d, fC151e] = true := by decide +kernel

noncomputable def aC152 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC152a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC152b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC152c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC152d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC152e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC152 : qC152.run scC15 [] aC152 [fC152a, fC152b, fC152c, fC152d, fC152e] = true := by decide +kernel

noncomputable def aC153 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC153a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC153b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC153c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC153d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC153e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC153 : qC153.run scC15 [] aC153 [fC153a, fC153b, fC153c, fC153d, fC153e] = true := by decide +kernel

noncomputable def aC154 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC154a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC154b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC154c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC154d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC154e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC154 : qC154.run scC15 [] aC154 [fC154a, fC154b, fC154c, fC154d, fC154e] = true := by decide +kernel

noncomputable def aC155 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAEDCBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC155a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC155b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC155c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC155d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC155e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC155 : qC155.run scC15 [] aC155 [fC155a, fC155b, fC155c, fC155d, fC155e] = true := by decide +kernel

noncomputable def aC156 : Tr := tieT% scC15 5 0 "AmDmDBmBCmCEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC156a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC156b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC156c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC156d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC156e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC156 : qC156.run scC15 [] aC156 [fC156a, fC156b, fC156c, fC156d, fC156e] = true := by decide +kernel

noncomputable def aC157 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC157a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC157b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC157c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC157d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC157e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC157 : qC157.run scC15 [] aC157 [fC157a, fC157b, fC157c, fC157d, fC157e] = true := by decide +kernel

noncomputable def aC158 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC158a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC158b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC158c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC158d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC158e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC158 : qC158.run scC15 [] aC158 [fC158a, fC158b, fC158c, fC158d, fC158e] = true := by decide +kernel

noncomputable def aC159 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC159a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC159b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC159c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC159d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC159e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC159 : qC159.run scC15 [] aC159 [fC159a, fC159b, fC159c, fC159d, fC159e] = true := by decide +kernel

noncomputable def aC1510 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCCAAmAmBmmmAAmBmmABmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC1510a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC1510b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1510c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC1510 : qC1510.run scC15 [] aC1510 [fC1510a, fC1510b, fC1510c] = true := by decide +kernel

noncomputable def aC1511 : Tr := tieT% scC15 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1511a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC1511b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC1511 : qC1511.run scC15 [] aC1511 [fC1511a, fC1511b] = true := by decide +kernel

noncomputable def aC1512 : Tr := tieT% scC15 3 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1512a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "m")
noncomputable def fC1512b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1512c : Tr × Tr := (tieT% scC15 3 5 "AmBmBABABABAq0;Bmtmmmmmmmmm", tieT% scC15 3 6 "m")
theorem rC1512 : qC1512.run scC15 [qC1511] aC1512 [fC1512a, fC1512b, fC1512c] = true := by decide +kernel

noncomputable def aC1513 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC1513a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC1513b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1513c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC1513 : qC1513.run scC15 [] aC1513 [fC1513a, fC1513b, fC1513c] = true := by decide +kernel

noncomputable def aC1514 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1514a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1514b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1514c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1514d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1514e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1514 : qC1514.run scC15 [] aC1514 [fC1514a, fC1514b, fC1514c, fC1514d, fC1514e] = true := by decide +kernel

noncomputable def aC1515 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1515a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1515b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1515c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1515d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1515e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1515 : qC1515.run scC15 [] aC1515 [fC1515a, fC1515b, fC1515c, fC1515d, fC1515e] = true := by decide +kernel

noncomputable def aC1516 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADECBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1516a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1516b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1516c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1516d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1516e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1516 : qC1516.run scC15 [] aC1516 [fC1516a, fC1516b, fC1516c, fC1516d, fC1516e] = true := by decide +kernel

noncomputable def aC1517 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1517a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1517b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1517c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1517d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1517e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1517 : qC1517.run scC15 [] aC1517 [fC1517a, fC1517b, fC1517c, fC1517d, fC1517e] = true := by decide +kernel

noncomputable def aC1518 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1518a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1518b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1518c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1518d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1518e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1518 : qC1518.run scC15 [] aC1518 [fC1518a, fC1518b, fC1518c, fC1518d, fC1518e] = true := by decide +kernel

noncomputable def aC1519 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1519a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1519b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1519c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1519d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1519e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1519 : qC1519.run scC15 [] aC1519 [fC1519a, fC1519b, fC1519c, fC1519d, fC1519e] = true := by decide +kernel

noncomputable def aC1520 : Tr := tieT% scC15 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1520a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC1520b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC1520 : qC1520.run scC15 [] aC1520 [fC1520a, fC1520b] = true := by decide +kernel

noncomputable def aC1521 : Tr := tieT% scC15 3 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1521a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "m")
noncomputable def fC1521b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1521c : Tr × Tr := (tieT% scC15 3 5 "AmBmBABABABAq0;BmttABtmmmmmmmBmABtmmmmmmmmm", tieT% scC15 3 6 "m")
theorem rC1521 : qC1521.run scC15 [qC1520] aC1521 [fC1521a, fC1521b, fC1521c] = true := by decide +kernel

noncomputable def aC1522 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmCAAmmmAmAmmmm"
noncomputable def fC1522a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC1522b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1522c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC1522 : qC1522.run scC15 [] aC1522 [fC1522a, fC1522b, fC1522c] = true := by decide +kernel

noncomputable def aC1523 : Tr := tieT% scC15 5 0 "AmEmEBmBCmCDmDACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1523a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1523b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1523c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1523d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1523e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1523 : qC1523.run scC15 [] aC1523 [fC1523a, fC1523b, fC1523c, fC1523d, fC1523e] = true := by decide +kernel

noncomputable def aC1524 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1524a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1524b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1524c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1524d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1524e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1524 : qC1524.run scC15 [] aC1524 [fC1524a, fC1524b, fC1524c, fC1524d, fC1524e] = true := by decide +kernel

noncomputable def aC1525 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1525a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1525b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1525c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1525d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1525e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1525 : qC1525.run scC15 [] aC1525 [fC1525a, fC1525b, fC1525c, fC1525d, fC1525e] = true := by decide +kernel

noncomputable def aC1526 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1526a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1526b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1526c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1526d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1526e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1526 : qC1526.run scC15 [] aC1526 [fC1526a, fC1526b, fC1526c, fC1526d, fC1526e] = true := by decide +kernel

noncomputable def aC1527 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC1527a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC1527b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1527c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC1527 : qC1527.run scC15 [] aC1527 [fC1527a, fC1527b, fC1527c] = true := by decide +kernel

noncomputable def aC1528 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC1528a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC1528b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC1528c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC1528 : qC1528.run scC15 [] aC1528 [fC1528a, fC1528b, fC1528c] = true := by decide +kernel

noncomputable def aC1529 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1529a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1529b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1529c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1529d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1529e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1529 : qC1529.run scC15 [] aC1529 [fC1529a, fC1529b, fC1529c, fC1529d, fC1529e] = true := by decide +kernel

noncomputable def aC1530 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1530a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC1530b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC1530c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC1530d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC1530e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC1530 : qC1530.run scC15 [] aC1530 [fC1530a, fC1530b, fC1530c, fC1530d, fC1530e] = true := by decide +kernel

noncomputable def aC1531 : Tr := tieT% scC15 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC1531a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC1531b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC1531 : qC1531.run scC15 [] aC1531 [fC1531a, fC1531b] = true := by decide +kernel

noncomputable def aC1532 : Tr := tieT% scC15 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC1532a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC1532b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC1532 : qC1532.run scC15 [] aC1532 [fC1532a, fC1532b] = true := by decide +kernel

noncomputable def aC1533 : Tr := tieT% scC15 2 0 "Amm"
noncomputable def fC1533a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC1533b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC1533 : qC1533.run scC15 [] aC1533 [fC1533a, fC1533b] = true := by decide +kernel

noncomputable def aC1534 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1534a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1534 : qC1534.run scC15 [] aC1534 [fC1534a] = true := by decide +kernel

noncomputable def aC1535 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1535a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1535 : qC1535.run scC15 [] aC1535 [fC1535a] = true := by decide +kernel

noncomputable def aC1536 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1536a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1536 : qC1536.run scC15 [] aC1536 [fC1536a] = true := by decide +kernel

noncomputable def aC1537 : Tr := tieT% scC15 1 0 "AmAAsAAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC1537a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1537 : qC1537.run scC15 [qC1534, qC1535, qC1536] aC1537 [fC1537a] = true := by decide +kernel

noncomputable def aC1538 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1538a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1538 : qC1538.run scC15 [] aC1538 [fC1538a] = true := by decide +kernel

noncomputable def aC1539 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1539a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1539 : qC1539.run scC15 [] aC1539 [fC1539a] = true := by decide +kernel

noncomputable def aC1540 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1540a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1540 : qC1540.run scC15 [] aC1540 [fC1540a] = true := by decide +kernel

noncomputable def aC1541 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1541a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1541 : qC1541.run scC15 [] aC1541 [fC1541a] = true := by decide +kernel

noncomputable def aC1542 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1542a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1542 : qC1542.run scC15 [] aC1542 [fC1542a] = true := by decide +kernel

noncomputable def aC1543 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1543a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1543 : qC1543.run scC15 [] aC1543 [fC1543a] = true := by decide +kernel

noncomputable def aC1544 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1544a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1544 : qC1544.run scC15 [] aC1544 [fC1544a] = true := by decide +kernel

noncomputable def aC1545 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1545a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1545 : qC1545.run scC15 [] aC1545 [fC1545a] = true := by decide +kernel

noncomputable def aC1546 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1546a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1546 : qC1546.run scC15 [] aC1546 [fC1546a] = true := by decide +kernel

noncomputable def aC1547 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1547a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1547 : qC1547.run scC15 [] aC1547 [fC1547a] = true := by decide +kernel

noncomputable def aC1548 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1548a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1548 : qC1548.run scC15 [] aC1548 [fC1548a] = true := by decide +kernel

noncomputable def aC1549 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1549a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1549 : qC1549.run scC15 [] aC1549 [fC1549a] = true := by decide +kernel

noncomputable def aC1550 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1550a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1550 : qC1550.run scC15 [] aC1550 [fC1550a] = true := by decide +kernel

noncomputable def aC1551 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1551a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1551 : qC1551.run scC15 [] aC1551 [fC1551a] = true := by decide +kernel

noncomputable def aC1552 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1552a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1552 : qC1552.run scC15 [] aC1552 [fC1552a] = true := by decide +kernel

noncomputable def aC1553 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1553a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1553 : qC1553.run scC15 [] aC1553 [fC1553a] = true := by decide +kernel

noncomputable def aC1554 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1554a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1554 : qC1554.run scC15 [] aC1554 [fC1554a] = true := by decide +kernel

noncomputable def aC1555 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1555a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1555 : qC1555.run scC15 [] aC1555 [fC1555a] = true := by decide +kernel

noncomputable def aC1556 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1556a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1556 : qC1556.run scC15 [] aC1556 [fC1556a] = true := by decide +kernel

noncomputable def aC1557 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1557a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1557 : qC1557.run scC15 [] aC1557 [fC1557a] = true := by decide +kernel

noncomputable def aC1558 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1558a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1558 : qC1558.run scC15 [] aC1558 [fC1558a] = true := by decide +kernel

noncomputable def aC1559 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1559a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1559 : qC1559.run scC15 [] aC1559 [fC1559a] = true := by decide +kernel

noncomputable def aC1560 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1560a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1560 : qC1560.run scC15 [] aC1560 [fC1560a] = true := by decide +kernel

noncomputable def aC1561 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1561a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1561 : qC1561.run scC15 [] aC1561 [fC1561a] = true := by decide +kernel

noncomputable def aC1562 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1562a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1562 : qC1562.run scC15 [] aC1562 [fC1562a] = true := by decide +kernel

noncomputable def aC1563 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1563a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1563 : qC1563.run scC15 [] aC1563 [fC1563a] = true := by decide +kernel

noncomputable def aC1564 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1564a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1564 : qC1564.run scC15 [] aC1564 [fC1564a] = true := by decide +kernel

noncomputable def aC1565 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1565a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1565 : qC1565.run scC15 [] aC1565 [fC1565a] = true := by decide +kernel

noncomputable def aC1566 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1566a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1566 : qC1566.run scC15 [] aC1566 [fC1566a] = true := by decide +kernel

noncomputable def aC1567 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1567a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1567 : qC1567.run scC15 [] aC1567 [fC1567a] = true := by decide +kernel

noncomputable def aC1568 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1568a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1568 : qC1568.run scC15 [] aC1568 [fC1568a] = true := by decide +kernel

noncomputable def aC1569 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1569a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1569 : qC1569.run scC15 [] aC1569 [fC1569a] = true := by decide +kernel

noncomputable def aC1570 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1570a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1570 : qC1570.run scC15 [] aC1570 [fC1570a] = true := by decide +kernel

noncomputable def aC1571 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1571a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1571 : qC1571.run scC15 [] aC1571 [fC1571a] = true := by decide +kernel

noncomputable def aC1572 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1572a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1572 : qC1572.run scC15 [] aC1572 [fC1572a] = true := by decide +kernel

noncomputable def aC1573 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1573a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1573 : qC1573.run scC15 [] aC1573 [fC1573a] = true := by decide +kernel

noncomputable def aC1574 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1574a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1574 : qC1574.run scC15 [] aC1574 [fC1574a] = true := by decide +kernel

noncomputable def aC1575 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1575a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1575 : qC1575.run scC15 [] aC1575 [fC1575a] = true := by decide +kernel

noncomputable def aC1576 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1576a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1576 : qC1576.run scC15 [] aC1576 [fC1576a] = true := by decide +kernel

noncomputable def aC1577 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1577a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1577 : qC1577.run scC15 [] aC1577 [fC1577a] = true := by decide +kernel

noncomputable def aC1578 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1578a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1578 : qC1578.run scC15 [] aC1578 [fC1578a] = true := by decide +kernel

noncomputable def aC1579 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1579a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1579 : qC1579.run scC15 [] aC1579 [fC1579a] = true := by decide +kernel

noncomputable def aC1580 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1580a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1580 : qC1580.run scC15 [] aC1580 [fC1580a] = true := by decide +kernel

noncomputable def aC1581 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1581a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1581 : qC1581.run scC15 [] aC1581 [fC1581a] = true := by decide +kernel

noncomputable def aC1582 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1582a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1582 : qC1582.run scC15 [] aC1582 [fC1582a] = true := by decide +kernel

noncomputable def aC1583 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1583a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1583 : qC1583.run scC15 [] aC1583 [fC1583a] = true := by decide +kernel

noncomputable def aC1584 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1584a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1584 : qC1584.run scC15 [] aC1584 [fC1584a] = true := by decide +kernel

noncomputable def aC1585 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1585a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1585 : qC1585.run scC15 [] aC1585 [fC1585a] = true := by decide +kernel

noncomputable def aC1586 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1586a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1586 : qC1586.run scC15 [] aC1586 [fC1586a] = true := by decide +kernel

noncomputable def aC1587 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1587a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1587 : qC1587.run scC15 [] aC1587 [fC1587a] = true := by decide +kernel

noncomputable def aC1588 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1588a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1588 : qC1588.run scC15 [] aC1588 [fC1588a] = true := by decide +kernel

noncomputable def aC1589 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1589a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1589 : qC1589.run scC15 [] aC1589 [fC1589a] = true := by decide +kernel

noncomputable def aC1590 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1590a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1590 : qC1590.run scC15 [] aC1590 [fC1590a] = true := by decide +kernel

noncomputable def aC1591 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1591a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1591 : qC1591.run scC15 [] aC1591 [fC1591a] = true := by decide +kernel

noncomputable def aC1592 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1592a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1592 : qC1592.run scC15 [] aC1592 [fC1592a] = true := by decide +kernel

noncomputable def aC1593 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1593a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1593 : qC1593.run scC15 [] aC1593 [fC1593a] = true := by decide +kernel

noncomputable def aC1594 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1594a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1594 : qC1594.run scC15 [] aC1594 [fC1594a] = true := by decide +kernel

noncomputable def aC1595 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1595a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1595 : qC1595.run scC15 [] aC1595 [fC1595a] = true := by decide +kernel

noncomputable def aC1596 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1596a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1596 : qC1596.run scC15 [] aC1596 [fC1596a] = true := by decide +kernel

noncomputable def aC1597 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1597a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1597 : qC1597.run scC15 [] aC1597 [fC1597a] = true := by decide +kernel

noncomputable def aC1598 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1598a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1598 : qC1598.run scC15 [] aC1598 [fC1598a] = true := by decide +kernel

noncomputable def aC1599 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC1599a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC1599 : qC1599.run scC15 [] aC1599 [fC1599a] = true := by decide +kernel

noncomputable def aC15100 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15100a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15100 : qC15100.run scC15 [] aC15100 [fC15100a] = true := by decide +kernel

noncomputable def aC15101 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15101a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15101 : qC15101.run scC15 [] aC15101 [fC15101a] = true := by decide +kernel

noncomputable def aC15102 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15102a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15102 : qC15102.run scC15 [] aC15102 [fC15102a] = true := by decide +kernel

noncomputable def aC15103 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15103a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15103 : qC15103.run scC15 [] aC15103 [fC15103a] = true := by decide +kernel

noncomputable def aC15104 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15104a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15104 : qC15104.run scC15 [] aC15104 [fC15104a] = true := by decide +kernel

noncomputable def aC15105 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15105a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15105 : qC15105.run scC15 [] aC15105 [fC15105a] = true := by decide +kernel

noncomputable def aC15106 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15106a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15106 : qC15106.run scC15 [] aC15106 [fC15106a] = true := by decide +kernel

noncomputable def aC15107 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15107a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15107 : qC15107.run scC15 [] aC15107 [fC15107a] = true := by decide +kernel

noncomputable def aC15108 : Tr := tieT% scC15 1 0 "Amm"
noncomputable def fC15108a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15108 : qC15108.run scC15 [] aC15108 [fC15108a] = true := by decide +kernel

noncomputable def aC15109 : Tr := tieT% scC15 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC15109a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC15109b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC15109 : qC15109.run scC15 [] aC15109 [fC15109a, fC15109b] = true := by decide +kernel

noncomputable def aC15110 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC15110a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC15110b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC15110c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC15110 : qC15110.run scC15 [] aC15110 [fC15110a, fC15110b, fC15110c] = true := by decide +kernel

noncomputable def aC15111 : Tr := tieT% scC15 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC15111a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "m")
noncomputable def fC15111b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC15111 : qC15111.run scC15 [] aC15111 [fC15111a, fC15111b] = true := by decide +kernel

noncomputable def aC15112 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmCmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC15112a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC15112b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC15112c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC15112 : qC15112.run scC15 [] aC15112 [fC15112a, fC15112b, fC15112c] = true := by decide +kernel

noncomputable def aC15113 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC15113a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC15113b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15113c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15113d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15113e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15113 : qC15113.run scC15 [] aC15113 [fC15113a, fC15113b, fC15113c, fC15113d, fC15113e] = true := by decide +kernel

noncomputable def aC15114 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC15114a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC15114b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15114c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15114d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15114e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15114 : qC15114.run scC15 [] aC15114 [fC15114a, fC15114b, fC15114c, fC15114d, fC15114e] = true := by decide +kernel

noncomputable def aC15115 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC15115a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC15115b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15115c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15115d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15115e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15115 : qC15115.run scC15 [] aC15115 [fC15115a, fC15115b, fC15115c, fC15115d, fC15115e] = true := by decide +kernel

noncomputable def aC15116 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC15116a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC15116b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15116c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15116d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15116e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15116 : qC15116.run scC15 [] aC15116 [fC15116a, fC15116b, fC15116c, fC15116d, fC15116e] = true := by decide +kernel

noncomputable def aC15117 : Tr := tieT% scC15 2 0 "AmBAABmBmBmAAmBmAmmmmmBABABBAAmAmAmmmAAmAmmABmmmBAmmmBmBAmmmAmmBmBABmmmAmAmmm"
noncomputable def fC15117a : Tr × Tr := (tieT% scC15 2 1 "m", tieT% scC15 2 2 "BmBmm")
noncomputable def fC15117b : Tr × Tr := (tieT% scC15 2 3 "m", tieT% scC15 2 4 "m")
theorem rC15117 : qC15117.run scC15 [] aC15117 [fC15117a, fC15117b] = true := by decide +kernel

noncomputable def aC15118 : Tr := tieT% scC15 1 0 "AmAAAAmAmmmmm"
noncomputable def fC15118a : Tr × Tr := (tieT% scC15 1 1 "m", tieT% scC15 1 2 "m")
theorem rC15118 : qC15118.run scC15 [] aC15118 [fC15118a] = true := by decide +kernel

noncomputable def aC15119 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBABABBAAmAmAmmmAAmAmmABmmmBAmmmBmBAmmmAmmBmBABmmmAmAmmm"
noncomputable def fC15119a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC15119b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC15119c : Tr × Tr := (tieT% scC15 3 5 "AmBAABmBmBmABmAq0;tmAtAmmmmmmmBABABABAq0;BAtmAmtmmmttABttBAAmmmmmAmmmBmAmmABmmmAAmAmmmAq1;ABtmtAmmmmmBmABttBAAmmmmmAmmmBmAmmAmmBmABBAAmmmmmBmBmmAmmBmABBAAmmmmmBmAmmm", tieT% scC15 3 6 "m")
theorem rC15119 : qC15119.run scC15 [qC15117, qC15118] aC15119 [fC15119a, fC15119b, fC15119c] = true := by decide +kernel

noncomputable def aC15120 : Tr := tieT% scC15 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmBAAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC15120a : Tr × Tr := (tieT% scC15 3 1 "m", tieT% scC15 3 2 "BmBmm")
noncomputable def fC15120b : Tr × Tr := (tieT% scC15 3 3 "m", tieT% scC15 3 4 "m")
noncomputable def fC15120c : Tr × Tr := (tieT% scC15 3 5 "m", tieT% scC15 3 6 "m")
theorem rC15120 : qC15120.run scC15 [] aC15120 [fC15120a, fC15120b, fC15120c] = true := by decide +kernel

noncomputable def aC15121 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC15121a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC15121b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15121c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15121d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15121e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15121 : qC15121.run scC15 [] aC15121 [fC15121a, fC15121b, fC15121c, fC15121d, fC15121e] = true := by decide +kernel

noncomputable def aC15122 : Tr := tieT% scC15 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC15122a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "m")
noncomputable def fC15122b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15122c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15122d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15122e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15122 : qC15122.run scC15 [] aC15122 [fC15122a, fC15122b, fC15122c, fC15122d, fC15122e] = true := by decide +kernel

noncomputable def aC15123 : Tr := tieT% scC15 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmABECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC15123a : Tr × Tr := (tieT% scC15 5 1 "m", tieT% scC15 5 2 "BmBmm")
noncomputable def fC15123b : Tr × Tr := (tieT% scC15 5 3 "m", tieT% scC15 5 4 "m")
noncomputable def fC15123c : Tr × Tr := (tieT% scC15 5 5 "m", tieT% scC15 5 6 "m")
noncomputable def fC15123d : Tr × Tr := (tieT% scC15 5 7 "m", tieT% scC15 5 8 "m")
noncomputable def fC15123e : Tr × Tr := (tieT% scC15 5 9 "m", tieT% scC15 5 10 "m")
theorem rC15123 : qC15123.run scC15 [] aC15123 [fC15123a, fC15123b, fC15123c, fC15123d, fC15123e] = true := by decide +kernel

noncomputable def tC150 : Tr := srch% scC15 nC150 "rrtttttmtt4mm4m03mmm24t4m3m2mm4m3m2mm3tm3tmm4tmt2mmmmt4mm42tmmm2m31mm1mtmm1tm4m3m2mm0tm1tmt4mmmmt4m3m0mm4tmt4mm4m3m2mm3mt1mm12tm4mmm04mmt4mm3m2mmtt2t4tmm34mmmmt0t1mmm2t44m3mt2mmm34t3mmtmmmmm1t4mtmmm0t3tmm2mmmt4t4mm4m3m2mm3m2tm42mmm1m0tm4mmt4mm4m3m1mm4tt4m3m2mmmm3tt43mmmmm2tmm1ttmmm0tt4m3m2mmmmt4t4m3m2mm4m3m2m1m0mt4mmm3tm43mmm2t4mm42m1mtmmmt1m0m4m3m2mm1tm4mm0t4mm40m0m4mm3m2mm4t4mm4m3m2mm3m2tm42mmm1m0tm0m4mmttm4mm4m3m2mm4m3m2m1m0mt4t4m3tmm0t2mmmttm4mm4m3m2m1m0mtmmtt4m3m2m1m0m4m3mmmm13t43m2m1m0mtm43mmm3mmtt43m2m1m0m43mmm3mmmm2t42m1m0tmmt2mm4mm3m2m1m0mtmmtt4mmmmt1m0m4mmtt41m0m4mmmmm0t40mtm4mm23m0mtm4mmmtt40m40m4mm3m2mm0m3m240m2mmm1m4mmmmt4ttm4mm34tm4mmm02mmtm4mm3tm43m2mmm12t4mm42mmtm3m2mmm0tm24mmmttm4mm4tm4mmt3m2mm3m2m0m4mmrmtttmmmmmtt4m3m2m1m0m4mrmttt0mmmmmmmmt1m0m1mmmt4m3m2m1mm3mmt23mmm4m3m2m0mmtt4tmt0mm4mm03t3mm4mm2tm4mm1tmmtmmtmmt344m1mm03m4mmm242mmm11mm0mm44m3m1mm342mm3m2mm24m32mmm14m1mm00mmmt4t4m3mm4m3m0mm3t3mm43mmm2t4mm4m3mm1t1mm4mm0tm0mmt4mm4m1mm34t4m3mm4m1mmt40mm1mm3mm2t2m4mm4mm1t1mm4mm0tt4mmm0mmt4m1mmmttt4t4mm4m3mm3tm4mm2tmm1tmm0mtm4mm4t1mm4m3mm03t4mm3mm22mtmm1tmmtmmtmmt4t3mm4mm33mm12tmmm0mtmm4t4mm4mm3tm4mm2tmm1m0mt4mmmt4tmtmm3tm4mm2tmm01tmmtmmtm4mm0t34tmmtmm2m1mm144mm3m2mmmtmmttt4tmm3tmm2tmm1tmm0mtmm4tmmt3m2m0mm3m2m1mmt34mm12mm0mm4m3m2m1m0mmtt3m2m1m0mm4m3m2m1mmt4m3m2m1mm4m3m2m1mmtttrttttttm5m4m1m0mtm5mm5m4m1m0m1mm5m1mm1mmtmmt1mm5m4mmtmtt5m1mm4m3mmt1t5m4mmmm5m4m3m2mmtttmtm4mmtt4m0mm4m3m2m1m0m0mmt4t0mmm3m20mm1tmmt0m4m3mm0mtmm04m3mmmtt4m3mm4m3m2mmt04m2mmm4m3m02mmmtt04t0mmt4mm4mm3tmm2tm2mm1tmmmm04t0mm3m0mm3t3m2mm3m4mm2tm2mm1ttmm0mmtmmtmmt034tm4mmtmm2tmm1mmtm4mm14t4mm4m3mm3t0mm43mmm2tm4mmtmm0tmmtmmttt34t4mm04mmmt4mm4mm2t4mmm1tmm0tmmtm1mm44mtm3mm3t3mm0mm2tmm1tmm0mttmmmt340mmm2m1m0mtmm04tm4mm34mm2m1mmtmmt4ttmmm3tmm12tmmtmm0tmmtmm3t4mm4mm1t2mmm0tmmtmmtttt4m3m2m1m0mm4m3m2m1m0mm4m3m2m1m0mmt4m3m2m1m0mm4m03m2mmmtt3m2m1mm4m1tmmmt4m3m2m1mm4m3m2m0mmttttttfmt3mm3mmtt3m2m1mm30mm22mm1mmtt33mm2t2mmm1m0t3mmmm3m2m1mm3m2m1mmtt13t3mm3mm2tmmm0tmmm33mm2tm2mm1m0tmmmtt233m2mm2mm1m0mm31mm2m1m0mm233m2mmtmm1tmm0tmmmttt33mm2m1m0mm33mm2tmm1m0mm3tmm2tmm1tmmtmmt3tmm2m1m0mm23mm1mmttt3m2m1mm3m2m1mmt3m2m1mm2mmtt3mmm3mmrtttrttttttm5m04m2mmtm5mm5m4m2m1m0m2mm5m2mm2mmtmmt2mm5m4mmtmtt5m0mm5m4m3mmt2t5mmmm5m4m1mmtttmtm4mmtt4m1mm4m3m2m0m1mmt4t1mmm3m21mm1tmmt0m01mmm0mtmm14mmmtt2mm4m3m2mmt14m3m2mmm4m3m1mmtt14t1mmt4mm3mm3tmmt2mm22mmmtm0mm14t1mm3m1mm3t3m2mm3m4mm2tm2mmttmm1mm0tmmtmmt14tm0mm3tmm2tmmm0mtm2mm04t4mm4m3mm3t1mm43mmm2tm4mm1tmmtmmtmmttt4t4mm1mm3t4mm4mm2t4mmm01tmmtmmtm2mm44mtm3mm3t3mm1mm2tmm01tmmmttmmmt41mm3m2m01mmtmm14tm4mm34mm2mm0mtmmt4ttmmm3tmm02tmmt1mm1mmtmm4tmm3tmm2tmm0t1mmmtmmtttt4m3m2m0mm4m3m2m0mm4m3m2m01mmmt34mm2m0mm4m13mmmtt3m2m0mm4m3m2m0mmt4m3m2m0mm4m3m2m1mmtttttt4mmmm4tmtmtmmtm3m2mmtt4tmm2tmmttm1mmt1m0mmm4m3m2mm4tmtmmt3m2m1mm3tmm2tmm1m0mmtt4ttmmm3ttmmmt2m1m0mtmm2m1m0mtmm4tmm23mmt1m0mm0mmt4tmm3m2tmm01mmm3t4mmm1t2mmm0mmttt4m3m2m1mt0mmm4m3m2m1m0mmt4m3m2m1m0mm4m3m2m1mmtt4m3m2m1mm3m2m0mmt4m3m2mm4m3m2mmtttttmtt0mm3mmt03mmmmtt3m2mm3m2m1mmttt3m22mm1mm3m2mm3m2m1mm3m2m1mmtt3tm3m1mm2tm0mm1tm1mmtm0mmt01303mmm2tmmmmm3m02m1mmmtt133mm2mm0mm3m2m1mm3tmm2m1m0mmttt3tmm2m1m0mm3tmm2m1m0mm3tmmt2m1mm2m1mmt23tmmm1m0mm3m1mmttt3m2m1mm3m1mmt3m2mm3mmttmmtmmtrtttttfmtm3mmt23m0tmmtm3mmtm10mmmtt30mm20m3m2mm10mmm30mm20mm1mm30mm20mm1mmtt3t0tmmm0mm120tmmtm1mm0tmmtmmtmm3t0mm0tmm0mm20mtm2mm10tmmtmmtmmt3t0m2mm0mmt20m2mm10mm0mm120mm0mmm30mtmm20m3mm10mtmm0mmttt3t0mtmm0mm20mtt3mmmm10mtmmtmm30mtmm20mm10mm0mm3t0mm0m3mmt20mm10mmm20mm10mmmt3t0mm0mm2tmm1tmmtmm230mm0mm10mmtmmttttmtt3mm3m2mmtt3m2mm2mm3mmtt3m2m0mm30tmmm20tmmtm2mm1mtm0m3mmt2t30m1mm0m0mm3m0mmt10mm0m3m2m1mm1mm30mm2m1mmttt130m3mm20mm0mm0mm30m3mm20m2mm10mm0m3mm30tmmtt0mmm3mm2t0mm0mm01tmmmt1mtmm1m3mmtt30m3mm20m2mm10mm0mm3m2m1mm30mtmm20mm10mm0mmttt30mt3mmm20mtmm10mmtmm30mtm3mm20mm10mm0mmt30mm2m1mm30mm2m1mmt13t0mmm2tmmtmmtmm3tmm2tmm1mmttttmtttmmm2mmttt2m1mm2m1mm2m1mmt1m0mm2m1mmttt2m1mm12mmmt2m0mm2m1mmt2m1mm2m1mmttt2m1mm2m1mm2mtmmt2m1mmt2mmmttt1mm2m1mmtt2mmmmtmm"
theorem cC150 : scC15.run [] [] tC150 nC150 = true := by decide +kernel

noncomputable def tC151 : Tr := srch% scC15 nC151 "rp0;rrtttrttttttm5m04m3mmtm5mm5m4m3m2m1m0m3mm5m3mm3mmtmmt3mm5m4mmtmtt5m0mm5m2mmt34mm2mm2mmtttmtm1mmtt4m2mm4m12mm0m2mmt4t2mmm3m122mmmt0m1mm0mtmm2mmtt4m3mm4m3m1mmt24mm1mm4m3m2mmtt24t2mmt4mm1mm3tmmtm1mm1mtm0mm24t2mm3m2mm3t01mmm3m4mmtm1mm1t1mm4mm0tmmtmmt24tm4mm3tmmtmm1m0mtm4mm4t4mm4m3mm3t2mm43mmm12tm4mmtmm0tmmtmmttt14t4mm2mm3t4mm4mm2t4mmmtmm0tmmtm4mm44mtm3mm3t3mm2mm012tmmtmmmttmmmt142mm3m2mm0mtmm24tm4mm34mmm01mmtmmt4ttmmm3tmm012tmmtmmtmmtmm4tmm3tmm1t2mmm0mtmmtttt14m3mm0mm4m3m1m0mm4m3m12mm0mmt34mm1m0mm4m2m1mmtt3m1mm4m3m1mmt4m3m1mm4m3m1mmtttttt4mmmm3tmtm4tmmmtm12mmmtt4tmm3mt1m0mmt1m0mm1mm3tmm12mmm4tmtmmt3m12mmm3tmm12tmmm0mmtt4ttmmm3ttmmmt12mm0mtmm12mm0mtmm3t4mm4mmt1m0mm2m1m0mmt4tmm3m12tmmm0mm3t4mmm0t12mmm1mmmttt4m13m2mmt0mmm4m3m12mm0mmt4m3m1m0mm4m3m1mmtt14mmm4m3m1mmt1mm4m3m1mmtttttmtt1mm3mmt1mmmtt3m2mm3m2m0mmttt3m23m1mm01mmm3m2mm03m2mmm3m2m0mmtt3tm3m0mm2tm1mm01tm0mmmmt131mm2tmmm0mm3m12mm0mmtt33mm2m01mmm3m2m0mm3tmm2m01mmmttt3tmm2m01mmm3tmm2m01mmm3tmmt02mmm02mmmt03tmm2m1mmm3m02mmmttt3m2m0mm013mmmmt3m2mm3mmttmmtmmrtttttt4mmmm4tmtmtmmtm3m02mmmtt4tmm3mt0mmt0mm0mm4m3m02mmm4tmtmmt3m02mmm03tmm2tmm1mmmtt4ttmmm3ttmmmt02m1mmtmm02mmtmm4tmm3mt02mmm2m0mmt4tmm3m02tmm1mmm0t4m3m2mm3m2mmmttt4m3m02mmm4m3m02mmmt4m3m02mmm4m03m2mmmtt4m3m0mm4m3m0mmt4m0mm3m0mmttttttttttt4q0;3m2m1m0q1;q2;4m3m2m1m0m4m2m1m0mm4m3m2m0m2mm4m2m1m0mm2m1mm2mmmtmmtt3mm24mmmt4m23mm1mm44mm3m2mmtt4m3mt2m1mmt2m1mm2mm34mm2m1mmt44mm3m2m1m0mm4t4mm3mm3tmm2tmm1m0mmttt4m3m2m1m0mmtt4m3m2m1m0mm4m3m2m1mm4m3m2m1mmt4m3m1m0mm4m3m01mmmtt4m2m1m0mm4m2m1m0mm4tmm3m2m1m0mmttt4m3m2m1m0mm4m3m2m0mmt4m3m2m1mm4m3m2m1mmtt3m2m1mm4m3m2mmt4m3m2mm4m3m2mmtttttmtt3mm3m2m0mmtt3tmm12mm0mm1mm3mmtt2mm3mm3m2mtmmttt03m2m1mmm33mm23mm1m0mm13tmm2tmmtmm0tmmtmmtt31mm2m11mm0mm3m2mm3m2m1mmttt3m2m1mm3m2m1mmt2m1mm3m2mmtt2m1mm3m2m1mm3m2m1mmttt3m2mm3m2mmt3m2mmmttmmmtrtttttmtmmtt3mm3mmt3tmm1mm2mmtt3m12mmm30mm20mtmm10mm0tmmmt30mtmm12t0mmmtmmt0mmm30mm2mmtt3t0mm0m1tmmm120tmmtm2mmt0mm0mmtm0mmt30mtmm20mm10mm0mm30tmm3mm20mm10mmmtt30m3mm20m3mm10mm0mm23mm1mm30mtmm20mm10mmmttt30mtmm20mtmm10mmtmm30mtmm20mm10mm0mmt3m20mm1mm30mm2m1mmt3tmm2tmm1tmmtmm30mm2tmm1mmttttmttm3mmt23mt0mmmtmm3mmtt3m2mm3m1mmt3m1mm30mm2mmtt3t0mm0mtmm20tmmtm3mmt1mm10mm0mm30tmmtmm2t0mm0mm10mmmtt230m3mm0mm10mmm3m2mm30mm20mm10mmmttt3t0m3mm0mm20mm1t0mmmtmm230mm0mm10mmmt3m2m1mm3m2m1mmt13tmmt2mm2mmm3m2m1mmtttmtt2mm02m1mmmt2m1m0mm0mmtt2m1mmt1mm2mmt2m1mm2m1mmttt2mm2mmt2mm2mmt2mmtmmttt2mm2mmtt2mmmmtmmrtrtttttftmmtm1mmtt313mm0mm21mmm31t3m1mmm0tmmm21tmm0m2tm3m1mmm1m0mmtt231m0m3m2mm1m0m321mmm21mmm1m0mm31m0mm21mm1m0mm313mm0mm21m0mm1m0mmttt31tmm0m2mm201mmm1tmm0mm313mm0m3mm21m0mm1m0mm231t3mmm0tmmt3mm3mm1tmm0tmmtm3mm1t3mmm0tmmtmmtt31m0m3m2mm21m0m23mmm1m0mm31m0mm21m0mm01mmm231tmm0mt3mm3mm1m0mtmm1m0mtmmttt231tmm0m3mm1m0mm1m0mm31m0m3mm21m0mm1m0mmt31m0mm21m0mm1m0mm31m0mm21m0mm1m0mmt3t1m0mm1m0mm21mtmmt1mm0mm30mm21m0mm1m0mmtttttmmtt3mm31m0mm2mmt0mm3mmtt31mm20mmm231tmmm1m0tmmm1mmt3t1m0m3mm0mmt20m23m1mmm1mm21mm0mm311mm0mm21mm1mmtt23t1tmm0tmmm013mmm3m2mm1ttmmm0tmmtm23mmm1tmm0tmmtmm3t13mm0m1mm0m3mm2t1m0mtmm1m0m2mm1tmmt0mm0mmtt301mm3m2mm21m0m2mm1m0mm31m0mm201mmm1mm31m0mtmm21m0mm1m0mmttt31tmm0mtmm21m0mm0tmmm31m0mt3mmm21m0mm1m0mmt30mm21mm1m0mm31m0mm21m0mm1m0mmt3t0mm1m0mm2t1mm1mmt0mm1mm31m0mm21mm1mmtttttmtm2mmttt20mmm2mmm2m1mmtt2tmm10mmm20mm10mm0mmt202mmm10mmm20mm1mmttt1202mmm0mm0mm20mm1mmt202mmm10mmm2m1mmt20mm10mmm2m1mmttt2m1mm12mmmt2m1mm1mmt2m1mmt2mmmttt2m1mm2m1mmtt2mmmmtmmtrtttttmmtt3mm30mm2mmt1m3mm3mmtt30mm21mmm230tmmm0tmmm0mmt3t0m3mm1mmt21m0m23m0mmm0mm20mm1mm3010mmmm201mmm0mmtt3t01tmmtmmm13mm0m23mmm20t1tmmm1mmtm23mmm0t1mm1mmtmm3t013mm3mm0mm1m0m3mm2t01mmtmm0m2mm0t1mmmtmmtt31m0m3m2mm20m2mm0mm301mmm21mm0mm301mmtmm201mmm01mmmttt30t1mmmtmm20tmmm1m0mm30mt3mmm20mm0mmt31m0mm20mm0mm30mm20mm0mmt3t1m0mm0mm2t0mm0mmt1mm0mm30mm20mm0mmttttmt1t3mmt31mmmm0tm3mmmtt3t1m0mm0mm21mt0m3m21mmmm1mm3m2mm31mm2mmtt3m2mm3m2mm3t1mm13mm0mm2t1mm1mmt1mm1mmttt231tmm0tmmm1m0mm1m0mm31m0m3mm21m0m32mm2mm1m0mm3t1m0mm1m0mm2t1m0mm1m0mmt1m0mm1m0mmtt231m0m3mm1m0mm1m0mm31m0mm21mm1mm31m0mtmm21m0mm0mmttt31m0mm21m0mm1m0mm31m0mtmm21m0mm1m0mmt30mm20mm1mm31m0mm21mm1mmt3t1mm1mm2t1mm1mmt1mm1mm3t1mm1mm21mmtmmtttt2mtmm2mmtt2m10mmm12m0mmmt20tmmm10mmm2mmtt2tmm10tmmmmt2m1mm1mmt2m1mm2m1mmttt2mm2mmt2mm1mmt2mmt2mmmttt2m1mm2mmtt2mmmmtmmtrtttttm2mmttt2mm2mm2mm20mm1m0mmtt2m1tmmm12tmm0mm0mmt2t0m2mmt0mtmmm10mm0mm20mm10mm0mmttt20m2mm10mm0mm20mm1mmt20mm1m0mm2m1mmt20mm1tmmtmm120mmmmttt2m1mm2m1mmt2m1mm2mmt2m1mmt2mmmttttttmmmttmmmtt20mmm22mmmt20mm1mm2mmtt20mm1tmmm2t0mmm1mmt20mm1mm2m1mmttt2mm12mmmt2mm2mmt2mmt2mmmttttttmtm1mmtm1mmttm1mm1mtmmtt1m0mm1mmt1mm1mmtt1mm1mmt1mmmtttmmtmmmttmmm"
theorem cC151 : scC15.run [nC150] [qC150, qC151, qC152] tC151 nC151 = true := by decide +kernel

noncomputable def tC152 : Tr := srch% scC15 nC152 "rtrrtttttm3mmtt4m1mm4m2mm4tm1mm023mtm2mm1mtm3mmt4m3mm4m3m1mmtt2t41m0mtmm32m4t1mmmm2mt4m31mmmtt0mmmm34mmm1tmm0tt4m2mmt4mmmmt4t3mm4m3m0mm23mt4mm2m4mm1m0tm3mmt4m2mm4m3m2m1m0mtm4m1mm4tt4m3m2m1m0m3mmmm2tt342mmm42m1m0m4mm2m1m0m3m4mmt3mmmm1ttmmm0tt4m3m1mmmmt24t1mm2tmmm3tm1mmt2mm2tmm1m0m4m3mm1m024mmmt23mmm04tm4m3mm23mtm4m3mmmt4m3mm4m3m2mm1ttt41m0mt3mmm231mm1mt40m4mm0m3m4mmmmmmm0tttt4m3m2mm4mmmmmt4t3m2mm4m3m2m1m0mt4m2mmt4m3m1mmm3t3m2mm43m2m1m0mtmtmm0mm12t42mm32mm2mm42m1m0mt2mmt0m4mmm30mtmtmm0mt2mmt42mm3m2mmmtm4m3mm0t4m2mm40m4m2mm3m20m24mmm1m0m3mmt1234tm4m2mmmtm4m3mmm0mt3mmt4mm4m3mm4t4m3m2mm4tm4m3mm3m02tm4m3mmmt4mtm3mm4m3m2mm343m2mmm2t42mm32mm2mm342tm4m3mm1m0mt4mm40mm3mm2mm2tm4m3mm1m0mttm4m3mm42mm3m2mm14mm0t4m1mm40mtm4m3mm20m3mtm4m3mmmtt2mm43mm3m2m1m0m2mm34t4m3mm4m13mm0mtm3mmm2tm4m3m2mm1m0t0mtm4mm4m3mmt4mt3mm3m2m1m0m3mm4t3mm4m3mmt3m2m1m0m4mm3m2m1m04mm4m3m2m1m0mrmmmrttttmmmmmmm4tmmt2m1mt0m0mtt3mmmm0mt4mt2mmmm2m1mm34mtmmt2m0mm2m1mmttt4m23mm1mm343mmm2m1mm4tt4mm2mm4m2mm23tm42mm2mmtmm1tmm0tmmtmmt4t3mmtt4m0mmmm3t41mm2mmtt42mmmmm2t4mmttmmm1t4mmttmmm0tmmm34t4mm3mmtmm2m1m0mtmtmmttt4t3mm4m1mm23t4mm2mmtm2mm1tmm0tmmm24t2mm3mm3tm4mmtmm01tmmtmmtm4mmt41mm23t4mm4mm0mm1tmm0mt4mmm243mm3mm1m0mmtt344mmm12mm0mm4tmm23mm1m0mm4t4mmm23tmmtmm1tmm0mtmmttttt4mmmm4mtm2mmt4tt4mmmm2ttmmmttm1m0mmttt0mmmmm4tmmt23mm1mm23mm1m0mmtt4ttm4mmtmm2t3tmmm3mmt01mmm1m0mtmm1t34mm2mm4m2mmt0mtmm0mmt4tmm23tmmmt1m0mm1m0mm4tmm23tmmm1m0mtmmttttmttm1mmt3mmmtt3mm2m1mmt23tmt1mmmt1mmttt3m2mmmmm1tmtmm0tmtmm0mm3m1mmtt3tm2mm12tm3mmm0mmt03t3mm2mm12tmmtmmmm32mm12mm0mmt23t3mmt3mmmtmm1tmm0mm3m12mmmttt3tmm12tmmm0mm13tmm2mm0mmt3tmm12tmmm0mm3m1mmt13tmm2mm0mm3m1mmrttttt4mmmm4mtm2mmt4tt4mmmm2ttmmmttm0mmttt1m0mmmmm4tmmt23mm0mm23mm0mmtt4ttm4mmtmm2t3tmmm3mmt1m0mm01mmtmm0t234mmmm4m2mmttmmmt4tmm23tmmmt0mm0mm4tmm023tmmm1mmtmmttttttttt4q0;2m1m0q1;q2;4m3m1m0m1mm4m3m1m0mm3m1m0mm3mmtmmtmmt4mtm3mm4m3m2m1mmtt4t4m2mmm2t3mmm1tmmmtt4m2m1mm4m2mm4m3m2m1mmt234mmm1m0mm4m23tmmm1m0mmttt0244m2mm32mmm1mmm4m23mm1m0mmtt4m2m1m0mm4m23mm1mm4m23mm1mmtt4m23mm0mm4m23mm0mm4m23mm1m0mmttttmt1mmt13tmm2mm0mtmm2m0mmttt3mmm3mmt1mm3m1mmttt3m1mm232mmm1m0mmt3ttmmm12mm0mm23mm01mmmt13t3mmtmm2tmmtmm0tmmtmm13m2mmmttt3tmm012tmmmmm3m12mmmt3m12mmm3m1mmt3m12mmm3m1mmtttmtt2mm12mtm1mm0mmt2tmm0t1mmmtmm02tmm11mmmt1mm1mmttt12tmmt0mm02mmm0tmmt2m1mm2m1mmtt21mmt12m011mmmm0mmm2m0mm2m0mm2tm1mm01tmmtmmmt2t2mm1mmt01t0mmmmtmm01mmm02t2mmtmm1t0mmmtmmtmmttt2m01mmm2m1m0mmt2m01mmm2m0mmt2m0tmmm2m0mmttt2m01mmm2m0mmt1mm2m0mmtt0mm2m0mmtt2mmmmrtrttttt4mmmm4mtm13mmmtt4tmm1tt3m2mmm3mmtm0mm4m13m2mmmt4tmm1t3mmmm4m13m2mmtmmtt1t34tmmtmm2tmmtmm4tmm3m2mmt0mm0mtmm4tmm0t13m2mmm13mmmtmmt4tmm1t3m2mm3m2mmt0mm0mm1t4m3mm4m3mm0mtmmttttttttt4q3;t13mm0q4;q5;3m2m0m4m3m2m0mm4m3m2m0m3mm13mm0mm3m2mm3mmmmtt3mm13mmmt14m3mmm44mm13mmmtt4tttmmmm1tt3m2mmmmm4tmm13m2mmmt4tmm3m12mm0mm4tm4mm13m2mm0mmttt4t4mmm1t3m2mm3mm0mm4m13mm0mm4ttmmm1t3m2mm3mmtm0mmtt4m13mm0mm4m13mm0mm24m3mm1mt0mmmttttmtt0mm3m0mmtt3tmm2m1mtmm2m0mm3mmtt0mm3mm3m0tm1mmmttt23mm0mm33mm023mm1mmm23tmmtmm1tmm0mtmmtt32mm02m1mmm3m02mmm3m02mmmttt3m02mmm3m01mmmt3m02mmm3m02mmmtt3m02mmm3m02mmm3m02mmmttt3m02mmm3m02mmmt3m01mmm3m02mmmtt3m0mm3m0mmt3m0mmmtttttmtt2m1mm3m2m1m0mm3ttm3m2mmt2m1m0mmmt2ttm32mm2mm32tmm1mm2t2m3mmm1tmm0m2mm1tm3m21mmm0mt3m2mm3m2m1m0mm2t32m1m0m2mtmtmm2m1m0mt32mm1mmttt3t2m0mmm2mt1m0mmmmmmm1t1m3m20m1m3m0mmmm0t3mmm3t3mm2tmm1m0mmt230mmm13mm0m2m1mm0232ttmmm1tmm0mtmt2mmmt2tt2mmmm1tmm0m1mm2m1mt0m2m1m0mmm11tmm3m20mtmt1mmmm3mmt23mm1m0m3mm33m2mm232mm2mm013m0mmm3m1m0mmtt3tmmt2m1m0m3m2tmm1tmm0tmmt3t3tmm1tmm0mtmt3mmmmt232ttmmm1tmm0tmmtmt3m2mmm2ttmmm1ttmmmt0mmt0m32m1mm2m0mmm131tmm0mtmt3mmm2t0mmt1m0m3mmm1tmm0mtmt3mmm030mtmtmm0m2tmt3mmmm3ttm3m2mm3m2m1mtm0m3mm2tmtm32m1m0mm22mm1mm1ttm3m1mm31mtm0m2mm21m0mm1m0mtm3mm0tm3m2tm0m2mmmt3m2m1m0mm23tm2m1mmmt1m0m3m2mm11m23mmm03mm3m2m1m0mtm3m2mmrttttt0mq6;mmmmmmmtt3mtt2mt0m1m0mm1m0mm2m1mm2m1mmmmt2m1m0mt0mmm2m1mmt3m2m1mm3m2mm3mt2m1mm2m1mmttt3m02mmm3t3mmm2m1m0mm3tmt3m2mmm2t3mmtmm1tmm0tmmmt3tmm2m1mt0mmt0mmm23t3mm3mmtmtmm1tmm0mmttt3tmm2tmm1m0mm3tmm2tmm1m0mmt23mm1m0mm3m2m1mmt3tmm1t2mm2mmt0mm0mm3m2m1m0mmttt3m2m1m0mm3m2m1m0mmt3m2m1mm3m1mmtt3m2m0mm3m2mmt3m2mmmttttttttttt2m1q7;0q8;q9;12m2m1mm00m2mm02m1mm2mm12m2mm01mm12mmm12mm0m2mm12mmm2mmmtmmt2mtmtmmt02m1mmm2m1mmtt2m1m0mm2m12mm0mmt2mt1m0mm1mm2m12mm0mmttt2m1mm2m1mm2m1mmt2m1mm2m1mmttt2mm1mmttmmmmrtttttttmmm2mmt2tm0tmmtm2mm10tmtmmmmt2t0mmm10mmm20mtmm10mm0mmtt2t0mmt0mmm10mttmmtttttmmmmmm0mtmm20tmmtm2mm10tmmtmm0mtmmt20tmmtmm10tmmtmm0mtmm2t0mmm10mtmmtmmttt120mm0mm0mm20mtmm10mm0mmt120mtmm0mm0mm12mmmtt2m1mm2m1mm2tmmt1mmmtt2tmmtmmtt2mmmmtmmtttttttttt2m0m1mm2mm1mm2mmmmtmmtt202mmm1mm20tmmm10tmmtmm0mmt20mm10mmm20mm10mmmtt20tmmm10mtmm0mm20t2mmmtm2mm10tmmtm2mm0tmmmt20tmmtmm10mtmm0mm12t0m2mm0mmt0mmmt0mmmttt20mm10mm0mm20mtmm10mm0mmt20mm1mm2m1mmt2tmmt1mmm2mt1mmmttt2mm1mmttmmmmtttttmtt1tmmm0mmt1mm011mmm0mmtttt1m0mmmm1mmt1t1mmm0mm01tmmmmttt1t1mmmm1mm1tmmtmmtt1mmm1mmttt0mmm0mmt1mmmttmmm"
theorem cC152 : scC15.run [] [qC153, qC154, qC155, qC156, qC157, qC158, qC159, qC1510, qC1512, qC1513] tC152 nC152 = true := by decide +kernel

end AK
