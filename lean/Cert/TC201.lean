import Cert.TC200

/-! # The search tree of box C20, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC200 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAAEBCmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAACBDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBmmmmACmmmAmAmmmmmmAEmmmmmmmEmCmmmmmm"
noncomputable def fC200a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC200b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC200c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC200d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC200e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC200 : qC200.run scC20 [] aC200 [fC200a, fC200b, fC200c, fC200d, fC200e] = true := by decide +kernel

noncomputable def aC201 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBmmmmACmmmAmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC201a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC201b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC201c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC201d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC201e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC201 : qC201.run scC20 [] aC201 [fC201a, fC201b, fC201c, fC201d, fC201e] = true := by decide +kernel

noncomputable def aC202 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCDmDCmAABDCmBDCmAAmDmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBAAmDmmmmmmmmmmmEADCEBADCEBDAAmCEBmmmmACmmmAmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC202a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC202b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC202c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC202d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC202e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC202 : qC202.run scC20 [] aC202 [fC202a, fC202b, fC202c, fC202d, fC202e] = true := by decide +kernel

noncomputable def aC203 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBDCmCDmEmEAABCEDmBCDmEAAmDmCmmmmmmmmmmmmmDCCmAABDCmBDCmAAmDmmmmmmmmmCEEmACDEmBACDEmBAAmDmmmmmmmmmmmEADCEBADCEBDAAmCEBmmmmACmmmAmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC203a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC203b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC203c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC203d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC203e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC203 : qC203.run scC20 [] aC203 [fC203a, fC203b, fC203c, fC203d, fC203e] = true := by decide +kernel

noncomputable def aC204 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCDmDCmEmEAABDECmBDCmEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEmmmADmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC204a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC204b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC204c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC204d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC204e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC204 : qC204.run scC20 [] aC204 [fC204a, fC204b, fC204c, fC204d, fC204e] = true := by decide +kernel

noncomputable def aC205 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCDmDCmEmEAAEBDCmBDCmEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEmmmADmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC205a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC205b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC205c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC205d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC205e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC205 : qC205.run scC20 [] aC205 [fC205a, fC205b, fC205c, fC205d, fC205e] = true := by decide +kernel

noncomputable def aC206 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC206a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC206b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC206c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC206 : qC206.run scC20 [] aC206 [fC206a, fC206b, fC206c] = true := by decide +kernel

noncomputable def aC207 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC207a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC207b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC207c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC207 : qC207.run scC20 [] aC207 [fC207a, fC207b, fC207c] = true := by decide +kernel

noncomputable def aC208 : Tr := tieT% scC20 3 0 "AAmAmBBmBmCCmCmBmCmAmAmmmmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABCmmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC208a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC208b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC208c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC208 : qC208.run scC20 [] aC208 [fC208a, fC208b, fC208c] = true := by decide +kernel

noncomputable def aC209 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC209a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC209b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC209c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC209d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC209e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC209 : qC209.run scC20 [] aC209 [fC209a, fC209b, fC209c, fC209d, fC209e] = true := by decide +kernel

noncomputable def aC2010 : Tr := tieT% scC20 5 0 "AmBmBEmECmCDmDAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2010a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2010b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2010c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2010d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2010e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2010 : qC2010.run scC20 [] aC2010 [fC2010a, fC2010b, fC2010c, fC2010d, fC2010e] = true := by decide +kernel

noncomputable def aC2011 : Tr := tieT% scC20 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2011a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2011b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2011c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2011d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2011e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2011 : qC2011.run scC20 [] aC2011 [fC2011a, fC2011b, fC2011c, fC2011d, fC2011e] = true := by decide +kernel

noncomputable def aC2012 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmmmmmm"
noncomputable def fC2012a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2012b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2012c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2012d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2012e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2012 : qC2012.run scC20 [] aC2012 [fC2012a, fC2012b, fC2012c, fC2012d, fC2012e] = true := by decide +kernel

noncomputable def aC2013 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2013a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2013b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2013c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2013d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2013e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2013 : qC2013.run scC20 [] aC2013 [fC2013a, fC2013b, fC2013c, fC2013d, fC2013e] = true := by decide +kernel

noncomputable def aC2014 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2014a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2014b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2014c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2014d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2014e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2014 : qC2014.run scC20 [] aC2014 [fC2014a, fC2014b, fC2014c, fC2014d, fC2014e] = true := by decide +kernel

noncomputable def aC2015 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEACEDBACDEBCAAmDmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC2015a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2015b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2015c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2015d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2015e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2015 : qC2015.run scC20 [] aC2015 [fC2015a, fC2015b, fC2015c, fC2015d, fC2015e] = true := by decide +kernel

noncomputable def aC2016 : Tr := tieT% scC20 5 0 "AmDmDBmBCmCEmEACDEBACDEBCAAmDmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC2016a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2016b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2016c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2016d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2016e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2016 : qC2016.run scC20 [] aC2016 [fC2016a, fC2016b, fC2016c, fC2016d, fC2016e] = true := by decide +kernel

noncomputable def aC2017 : Tr := tieT% scC20 2 0 "Amm"
noncomputable def fC2017a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "m")
noncomputable def fC2017b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC2017 : qC2017.run scC20 [] aC2017 [fC2017a, fC2017b] = true := by decide +kernel

noncomputable def aC2018 : Tr := tieT% scC20 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC2018a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "m")
noncomputable def fC2018b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC2018 : qC2018.run scC20 [] aC2018 [fC2018a, fC2018b] = true := by decide +kernel

noncomputable def aC2019 : Tr := tieT% scC20 3 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC2019a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "m")
noncomputable def fC2019b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2019c : Tr × Tr := (tieT% scC20 3 5 "AmBmBABABABAq0;Bmttmmmmmmmmmm", tieT% scC20 3 6 "m")
theorem rC2019 : qC2019.run scC20 [qC2018] aC2019 [fC2019a, fC2019b, fC2019c] = true := by decide +kernel

noncomputable def aC2020 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC2020a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC2020b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2020c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC2020 : qC2020.run scC20 [] aC2020 [fC2020a, fC2020b, fC2020c] = true := by decide +kernel

noncomputable def aC2021 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmEmEEEECmCCCCmmmmmmmmmmmmBCDmDCmEmEAABDECmBDCmEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACEDBACDEBCAAmDEBmmmmAEmmmAmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC2021a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2021b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2021c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2021d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2021e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2021 : qC2021.run scC20 [] aC2021 [fC2021a, fC2021b, fC2021c, fC2021d, fC2021e] = true := by decide +kernel

noncomputable def aC2022 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCDmDCmAABDCmBDCmAAmDmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBAAmDmmmmmmmmmmmEADCEBADCEBDAAmCEBmmmmACmmmAmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2022a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2022b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2022c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2022d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2022e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2022 : qC2022.run scC20 [] aC2022 [fC2022a, fC2022b, fC2022c, fC2022d, fC2022e] = true := by decide +kernel

noncomputable def aC2023 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmAADBCmBDCmAAmDmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBAAmDmmmmmmmmmmmEADCEBADCEBDAAmCEBmmmmAEmmmAmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2023a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2023b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2023c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2023d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2023e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2023 : qC2023.run scC20 [] aC2023 [fC2023a, fC2023b, fC2023c, fC2023d, fC2023e] = true := by decide +kernel

noncomputable def aC2024 : Tr := tieT% scC20 2 0 "Amm"
noncomputable def fC2024a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "m")
noncomputable def fC2024b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC2024 : qC2024.run scC20 [] aC2024 [fC2024a, fC2024b] = true := by decide +kernel

noncomputable def aC2025 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC2025a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC2025b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2025c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC2025 : qC2025.run scC20 [] aC2025 [fC2025a, fC2025b, fC2025c] = true := by decide +kernel

noncomputable def aC2026 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBmmmmACmmmAmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC2026a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2026b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2026c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2026d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2026e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2026 : qC2026.run scC20 [] aC2026 [fC2026a, fC2026b, fC2026c, fC2026d, fC2026e] = true := by decide +kernel

noncomputable def aC2027 : Tr := tieT% scC20 2 0 "Amm"
noncomputable def fC2027a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "m")
noncomputable def fC2027b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC2027 : qC2027.run scC20 [] aC2027 [fC2027a, fC2027b] = true := by decide +kernel

noncomputable def aC2028 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2028a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2028 : qC2028.run scC20 [] aC2028 [fC2028a] = true := by decide +kernel

noncomputable def aC2029 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2029a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2029 : qC2029.run scC20 [] aC2029 [fC2029a] = true := by decide +kernel

noncomputable def aC2030 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2030a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2030 : qC2030.run scC20 [] aC2030 [fC2030a] = true := by decide +kernel

noncomputable def aC2031 : Tr := tieT% scC20 1 0 "AmAAsAAmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAmmm0mttA0q1;m0mq2;Am0mmAmmAm0mmAmmmmmAAmmmmm"
noncomputable def fC2031a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2031 : qC2031.run scC20 [qC2028, qC2029, qC2030] aC2031 [fC2031a] = true := by decide +kernel

noncomputable def aC2032 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2032a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2032 : qC2032.run scC20 [] aC2032 [fC2032a] = true := by decide +kernel

noncomputable def aC2033 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2033a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2033 : qC2033.run scC20 [] aC2033 [fC2033a] = true := by decide +kernel

noncomputable def aC2034 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2034a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2034 : qC2034.run scC20 [] aC2034 [fC2034a] = true := by decide +kernel

noncomputable def aC2035 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2035a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2035 : qC2035.run scC20 [] aC2035 [fC2035a] = true := by decide +kernel

noncomputable def aC2036 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2036a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2036 : qC2036.run scC20 [] aC2036 [fC2036a] = true := by decide +kernel

noncomputable def aC2037 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2037a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2037 : qC2037.run scC20 [] aC2037 [fC2037a] = true := by decide +kernel

noncomputable def aC2038 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2038a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2038 : qC2038.run scC20 [] aC2038 [fC2038a] = true := by decide +kernel

noncomputable def aC2039 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2039a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2039 : qC2039.run scC20 [] aC2039 [fC2039a] = true := by decide +kernel

noncomputable def aC2040 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2040a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2040 : qC2040.run scC20 [] aC2040 [fC2040a] = true := by decide +kernel

noncomputable def aC2041 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2041a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2041 : qC2041.run scC20 [] aC2041 [fC2041a] = true := by decide +kernel

noncomputable def aC2042 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2042a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2042 : qC2042.run scC20 [] aC2042 [fC2042a] = true := by decide +kernel

noncomputable def aC2043 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2043a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2043 : qC2043.run scC20 [] aC2043 [fC2043a] = true := by decide +kernel

noncomputable def aC2044 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2044a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2044 : qC2044.run scC20 [] aC2044 [fC2044a] = true := by decide +kernel

noncomputable def aC2045 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2045a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2045 : qC2045.run scC20 [] aC2045 [fC2045a] = true := by decide +kernel

noncomputable def aC2046 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2046a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2046 : qC2046.run scC20 [] aC2046 [fC2046a] = true := by decide +kernel

noncomputable def aC2047 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2047a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2047 : qC2047.run scC20 [] aC2047 [fC2047a] = true := by decide +kernel

noncomputable def aC2048 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2048a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2048 : qC2048.run scC20 [] aC2048 [fC2048a] = true := by decide +kernel

noncomputable def aC2049 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2049a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2049 : qC2049.run scC20 [] aC2049 [fC2049a] = true := by decide +kernel

noncomputable def aC2050 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2050a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2050 : qC2050.run scC20 [] aC2050 [fC2050a] = true := by decide +kernel

noncomputable def aC2051 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2051a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2051 : qC2051.run scC20 [] aC2051 [fC2051a] = true := by decide +kernel

noncomputable def aC2052 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2052a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2052 : qC2052.run scC20 [] aC2052 [fC2052a] = true := by decide +kernel

noncomputable def aC2053 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2053a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2053 : qC2053.run scC20 [] aC2053 [fC2053a] = true := by decide +kernel

noncomputable def aC2054 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2054a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2054 : qC2054.run scC20 [] aC2054 [fC2054a] = true := by decide +kernel

noncomputable def aC2055 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2055a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2055 : qC2055.run scC20 [] aC2055 [fC2055a] = true := by decide +kernel

noncomputable def aC2056 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2056a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2056 : qC2056.run scC20 [] aC2056 [fC2056a] = true := by decide +kernel

noncomputable def aC2057 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2057a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2057 : qC2057.run scC20 [] aC2057 [fC2057a] = true := by decide +kernel

noncomputable def aC2058 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2058a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2058 : qC2058.run scC20 [] aC2058 [fC2058a] = true := by decide +kernel

noncomputable def aC2059 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2059a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2059 : qC2059.run scC20 [] aC2059 [fC2059a] = true := by decide +kernel

noncomputable def aC2060 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2060a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2060 : qC2060.run scC20 [] aC2060 [fC2060a] = true := by decide +kernel

noncomputable def aC2061 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2061a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2061 : qC2061.run scC20 [] aC2061 [fC2061a] = true := by decide +kernel

noncomputable def aC2062 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2062a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2062 : qC2062.run scC20 [] aC2062 [fC2062a] = true := by decide +kernel

noncomputable def aC2063 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2063a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2063 : qC2063.run scC20 [] aC2063 [fC2063a] = true := by decide +kernel

noncomputable def aC2064 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2064a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2064 : qC2064.run scC20 [] aC2064 [fC2064a] = true := by decide +kernel

noncomputable def aC2065 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2065a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2065 : qC2065.run scC20 [] aC2065 [fC2065a] = true := by decide +kernel

noncomputable def aC2066 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2066a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2066 : qC2066.run scC20 [] aC2066 [fC2066a] = true := by decide +kernel

noncomputable def aC2067 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2067a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2067 : qC2067.run scC20 [] aC2067 [fC2067a] = true := by decide +kernel

noncomputable def aC2068 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2068a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2068 : qC2068.run scC20 [] aC2068 [fC2068a] = true := by decide +kernel

noncomputable def aC2069 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2069a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2069 : qC2069.run scC20 [] aC2069 [fC2069a] = true := by decide +kernel

noncomputable def aC2070 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2070a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2070 : qC2070.run scC20 [] aC2070 [fC2070a] = true := by decide +kernel

noncomputable def aC2071 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2071a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2071 : qC2071.run scC20 [] aC2071 [fC2071a] = true := by decide +kernel

noncomputable def aC2072 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2072a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2072 : qC2072.run scC20 [] aC2072 [fC2072a] = true := by decide +kernel

noncomputable def aC2073 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2073a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2073 : qC2073.run scC20 [] aC2073 [fC2073a] = true := by decide +kernel

noncomputable def aC2074 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2074a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2074 : qC2074.run scC20 [] aC2074 [fC2074a] = true := by decide +kernel

noncomputable def aC2075 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2075a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2075 : qC2075.run scC20 [] aC2075 [fC2075a] = true := by decide +kernel

noncomputable def aC2076 : Tr := tieT% scC20 1 0 "Amm"
noncomputable def fC2076a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2076 : qC2076.run scC20 [] aC2076 [fC2076a] = true := by decide +kernel

noncomputable def aC2077 : Tr := tieT% scC20 5 0 "Amm"
noncomputable def fC2077a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2077b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2077c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2077d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2077e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2077 : qC2077.run scC20 [] aC2077 [fC2077a, fC2077b, fC2077c, fC2077d, fC2077e] = true := by decide +kernel

noncomputable def aC2078 : Tr := tieT% scC20 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2078a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2078b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2078c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2078d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2078e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2078 : qC2078.run scC20 [] aC2078 [fC2078a, fC2078b, fC2078c, fC2078d, fC2078e] = true := by decide +kernel

noncomputable def aC2079 : Tr := tieT% scC20 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC2079a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2079b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2079c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2079d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2079e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2079 : qC2079.run scC20 [] aC2079 [fC2079a, fC2079b, fC2079c, fC2079d, fC2079e] = true := by decide +kernel

noncomputable def aC2080 : Tr := tieT% scC20 5 0 "Amm"
noncomputable def fC2080a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2080b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2080c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2080d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2080e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2080 : qC2080.run scC20 [] aC2080 [fC2080a, fC2080b, fC2080c, fC2080d, fC2080e] = true := by decide +kernel

noncomputable def aC2081 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmAABDCmBDCmAAmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBAAmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2081a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2081b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2081c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2081d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2081e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2081 : qC2081.run scC20 [] aC2081 [fC2081a, fC2081b, fC2081c, fC2081d, fC2081e] = true := by decide +kernel

noncomputable def aC2082 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmAABDCmBDCmAAmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBAAmmmmmmmmmmmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2082a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2082b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2082c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2082d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2082e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2082 : qC2082.run scC20 [] aC2082 [fC2082a, fC2082b, fC2082c, fC2082d, fC2082e] = true := by decide +kernel

noncomputable def aC2083 : Tr := tieT% scC20 5 0 "Amm"
noncomputable def fC2083a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2083b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2083c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2083d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2083e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2083 : qC2083.run scC20 [] aC2083 [fC2083a, fC2083b, fC2083c, fC2083d, fC2083e] = true := by decide +kernel

noncomputable def aC2084 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmmmmmmmmmmm"
noncomputable def fC2084a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC2084b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2084c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2084d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2084e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2084 : qC2084.run scC20 [] aC2084 [fC2084a, fC2084b, fC2084c, fC2084d, fC2084e] = true := by decide +kernel

noncomputable def aC2085 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEAABDECmBDCmEAAmmmmmmmmmmmmmCDDmAABCDmBCDmAAmmmmmmmmmDEEmACEmDBACEmDBAAmmmmmmmmmmmEACDEBACDEBCAAmDmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC2085a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2085b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2085c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2085d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2085e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2085 : qC2085.run scC20 [] aC2085 [fC2085a, fC2085b, fC2085c, fC2085d, fC2085e] = true := by decide +kernel

noncomputable def aC2086 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmCBAmmmBmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmCAAmmmAmAmmmm"
noncomputable def fC2086a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC2086b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2086c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC2086 : qC2086.run scC20 [] aC2086 [fC2086a, fC2086b, fC2086c] = true := by decide +kernel

noncomputable def aC2087 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC2087a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC2087b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2087c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC2087 : qC2087.run scC20 [] aC2087 [fC2087a, fC2087b, fC2087c] = true := by decide +kernel

noncomputable def aC2088 : Tr := tieT% scC20 5 0 "AmCDmDCmEmEAADECmDCmEAAmDmmmmmmmmmmmCBAACCBmBmBmAAmCDmDDDDmmmmmmmmmmmBDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEBAmmmmmADmmmAmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC2088a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2088b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2088c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2088d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2088e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2088 : qC2088.run scC20 [] aC2088 [fC2088a, fC2088b, fC2088c, fC2088d, fC2088e] = true := by decide +kernel

noncomputable def aC2089 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCDmDCmEmEAABDECmDCmBEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEmmmAEmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC2089a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2089b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2089c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2089d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2089e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2089 : qC2089.run scC20 [] aC2089 [fC2089a, fC2089b, fC2089c, fC2089d, fC2089e] = true := by decide +kernel

noncomputable def aC2090 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2090a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2090b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2090c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2090d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2090e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2090 : qC2090.run scC20 [] aC2090 [fC2090a, fC2090b, fC2090c, fC2090d, fC2090e] = true := by decide +kernel

noncomputable def aC2091 : Tr := tieT% scC20 5 0 "AmDmDEmEBmBCmCADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2091a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2091b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2091c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2091d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2091e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2091 : qC2091.run scC20 [] aC2091 [fC2091a, fC2091b, fC2091c, fC2091d, fC2091e] = true := by decide +kernel

noncomputable def aC2092 : Tr := tieT% scC20 2 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBAAmmmAmAmmm"
noncomputable def fC2092a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "BmBmm")
noncomputable def fC2092b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC2092 : qC2092.run scC20 [] aC2092 [fC2092a, fC2092b] = true := by decide +kernel

noncomputable def aC2093 : Tr := tieT% scC20 1 0 "AmAAAAmAmmmmm"
noncomputable def fC2093a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC2093 : qC2093.run scC20 [] aC2093 [fC2093a] = true := by decide +kernel

noncomputable def aC2094 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBAAmmmAmAmmm"
noncomputable def fC2094a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC2094b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2094c : Tr × Tr := (tieT% scC20 3 5 "AmBAABmBmBmABmAq0;ABmttmAtmAmmmtAmmmmmmmBABABABAq0;BABttmABtmAmmmmtAmmmttmmmmttABtttABAmmmBmBmmAmmmAmmmABmmmABAAmmmAtmmmmAAmtmmmAq1;ABtBtmABtmAmmmmmtAmmmmmBmABtttABAmmmBmBmmAmmmAmmmABmmmAmmBmABtABAmmmBmBmmAmmmBmAmmAmmBmABABBmmmBmAmmmBmAmmm", tieT% scC20 3 6 "m")
theorem rC2094 : qC2094.run scC20 [qC2092, qC2093] aC2094 [fC2094a, fC2094b, fC2094c] = true := by decide +kernel

noncomputable def aC2095 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmCmABmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC2095a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC2095b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC2095c : Tr × Tr := (tieT% scC20 3 5 "m", tieT% scC20 3 6 "m")
theorem rC2095 : qC2095.run scC20 [] aC2095 [fC2095a, fC2095b, fC2095c] = true := by decide +kernel

noncomputable def aC2096 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC2096a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "EmEmm")
noncomputable def fC2096b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2096c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2096d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2096e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2096 : qC2096.run scC20 [] aC2096 [fC2096a, fC2096b, fC2096c, fC2096d, fC2096e] = true := by decide +kernel

noncomputable def aC2097 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC2097a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2097b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2097c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2097d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2097e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2097 : qC2097.run scC20 [] aC2097 [fC2097a, fC2097b, fC2097c, fC2097d, fC2097e] = true := by decide +kernel

noncomputable def aC2098 : Tr := tieT% scC20 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC2098a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "m")
noncomputable def fC2098b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC2098 : qC2098.run scC20 [] aC2098 [fC2098a, fC2098b] = true := by decide +kernel

noncomputable def aC2099 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmAABDCmBDCmAAmDmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmDmCmmmmmmmmmmmmDEEmADEmCBACDEmBAAmDmmmmmmmmmmmEADCEBADCEBDAAmCEBmmmmACmmmAmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC2099a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC2099b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC2099c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC2099d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC2099e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC2099 : qC2099.run scC20 [] aC2099 [fC2099a, fC2099b, fC2099c, fC2099d, fC2099e] = true := by decide +kernel

noncomputable def aC20100 : Tr := tieT% scC20 5 0 "Amm"
noncomputable def fC20100a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC20100b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC20100c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC20100d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC20100e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC20100 : qC20100.run scC20 [] aC20100 [fC20100a, fC20100b, fC20100c, fC20100d, fC20100e] = true := by decide +kernel

noncomputable def aC20101 : Tr := tieT% scC20 2 0 "AmBmBABABAAmBmmBmmmmmmm"
noncomputable def fC20101a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "m")
noncomputable def fC20101b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC20101 : qC20101.run scC20 [] aC20101 [fC20101a, fC20101b] = true := by decide +kernel

noncomputable def aC20102 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBmmmmACmmmAmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC20102a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC20102b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC20102c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC20102d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC20102e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC20102 : qC20102.run scC20 [] aC20102 [fC20102a, fC20102b, fC20102c, fC20102d, fC20102e] = true := by decide +kernel

noncomputable def aC20103 : Tr := tieT% scC20 5 0 "Amm"
noncomputable def fC20103a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "m")
noncomputable def fC20103b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC20103c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC20103d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC20103e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC20103 : qC20103.run scC20 [] aC20103 [fC20103a, fC20103b, fC20103c, fC20103d, fC20103e] = true := by decide +kernel

noncomputable def aC20104 : Tr := tieT% scC20 5 0 "AmBAABmBmBmAAmCmCCCCmmmmmmmmBCDmDCmEmEAABDECmDCmBEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEmmmAEmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC20104a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC20104b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC20104c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC20104d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC20104e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC20104 : qC20104.run scC20 [] aC20104 [fC20104a, fC20104b, fC20104c, fC20104d, fC20104e] = true := by decide +kernel

noncomputable def aC20105 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC20105a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC20105b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC20105c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC20105d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC20105e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC20105 : qC20105.run scC20 [] aC20105 [fC20105a, fC20105b, fC20105c, fC20105d, fC20105e] = true := by decide +kernel

noncomputable def aC20106 : Tr := tieT% scC20 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmEmDmmmmmm"
noncomputable def fC20106a : Tr × Tr := (tieT% scC20 5 1 "m", tieT% scC20 5 2 "BmBmm")
noncomputable def fC20106b : Tr × Tr := (tieT% scC20 5 3 "m", tieT% scC20 5 4 "m")
noncomputable def fC20106c : Tr × Tr := (tieT% scC20 5 5 "m", tieT% scC20 5 6 "m")
noncomputable def fC20106d : Tr × Tr := (tieT% scC20 5 7 "m", tieT% scC20 5 8 "m")
noncomputable def fC20106e : Tr × Tr := (tieT% scC20 5 9 "m", tieT% scC20 5 10 "m")
theorem rC20106 : qC20106.run scC20 [] aC20106 [fC20106a, fC20106b, fC20106c, fC20106d, fC20106e] = true := by decide +kernel

noncomputable def aC20107 : Tr := tieT% scC20 2 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBAAmmmAmAmmm"
noncomputable def fC20107a : Tr × Tr := (tieT% scC20 2 1 "m", tieT% scC20 2 2 "BmBmm")
noncomputable def fC20107b : Tr × Tr := (tieT% scC20 2 3 "m", tieT% scC20 2 4 "m")
theorem rC20107 : qC20107.run scC20 [] aC20107 [fC20107a, fC20107b] = true := by decide +kernel

noncomputable def aC20108 : Tr := tieT% scC20 1 0 "AmAAAAmAmmmmm"
noncomputable def fC20108a : Tr × Tr := (tieT% scC20 1 1 "m", tieT% scC20 1 2 "m")
theorem rC20108 : qC20108.run scC20 [] aC20108 [fC20108a] = true := by decide +kernel

noncomputable def aC20109 : Tr := tieT% scC20 3 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBAAmmmAmAmmm"
noncomputable def fC20109a : Tr × Tr := (tieT% scC20 3 1 "m", tieT% scC20 3 2 "BmBmm")
noncomputable def fC20109b : Tr × Tr := (tieT% scC20 3 3 "m", tieT% scC20 3 4 "m")
noncomputable def fC20109c : Tr × Tr := (tieT% scC20 3 5 "AmBAABmBmBmABmAq0;ABmttmAtmAmmmtAmmmmmmmBABABABAq0;BABttmABtmAmmmmtAmmmttmmmmttABtttABAmmmBmBmmAmmmAmmmABmmmABAAmmmAtmmmmAAmtmmmAq1;ABtBtmABtmAmmmmmtAmmmmmBmABtttABAmmmBmBmmAmmmAmmmABmmmAmmBmABtABAmmmBmBmmAmmmBmAmmAmmBmABABBmmmBmAmmmBmAmmm", tieT% scC20 3 6 "m")
theorem rC20109 : qC20109.run scC20 [qC20107, qC20108] aC20109 [fC20109a, fC20109b, fC20109c] = true := by decide +kernel

end AK
