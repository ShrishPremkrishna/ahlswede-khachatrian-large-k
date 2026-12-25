import Cert.TC190

/-! # The search tree of box C19, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC190 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmmmmmBCEmECmAABECmBECmAAmmmmmmmmmmCDEmEDmACEDmBAEDmCBAAmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC190a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC190b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC190c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC190d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC190e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC190 : qC190.run scC19 [] aC190 [fC190a, fC190b, fC190c, fC190d, fC190e] = true := by decide +kernel

noncomputable def aC191 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmmmmmBCEmECmAABECmBECmAAmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC191a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC191b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC191c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC191d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC191e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC191 : qC191.run scC19 [] aC191 [fC191a, fC191b, fC191c, fC191d, fC191e] = true := by decide +kernel

noncomputable def aC192 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBmmmmACmmmAmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC192a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC192b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC192c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC192d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC192e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC192 : qC192.run scC19 [] aC192 [fC192a, fC192b, fC192c, fC192d, fC192e] = true := by decide +kernel

noncomputable def aC193 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmCmCCCCDmDDDDmmmmmmmmmmmmBCDmDCmAABDCmBDCmAAmDmmmmmmmmmmCDDmEmEAAEBCDmEDmBCAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBAAmDmmmmmmmmmmmEADECBADCEBDAAmCEBmmmmAEmmmAmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC193a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC193b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC193c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC193d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC193e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC193 : qC193.run scC19 [] aC193 [fC193a, fC193b, fC193c, fC193d, fC193e] = true := by decide +kernel

noncomputable def aC194 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEAABDECmBDCmEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEBmmmmADmmmAmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC194a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC194b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC194c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC194d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC194e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC194 : qC194.run scC19 [] aC194 [fC194a, fC194b, fC194c, fC194d, fC194e] = true := by decide +kernel

noncomputable def aC195 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCDmDCmEmEAABDECmBDCmEAAmCmDmmmmmmmmmmmmmCDDmAABCDmBCDmAAmCmmmmmmmmmDEEmACEmDBACEmDBAAmCmmmmmmmmmmmEACDEBACDEBCAAmDEBmmmmADmmmAmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC195a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC195b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC195c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC195d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC195e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC195 : qC195.run scC19 [] aC195 [fC195a, fC195b, fC195c, fC195d, fC195e] = true := by decide +kernel

noncomputable def aC196 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmACBmmBmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC196a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC196b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC196c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC196 : qC196.run scC19 [] aC196 [fC196a, fC196b, fC196c] = true := by decide +kernel

noncomputable def aC197 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmABCmmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC197a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC197b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC197c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC197 : qC197.run scC19 [] aC197 [fC197a, fC197b, fC197c] = true := by decide +kernel

noncomputable def aC198 : Tr := tieT% scC19 3 0 "AAmAmCCmCmBBmBmBmCmAmAmmmmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmCAmBmmBmmABCmmCmAmmmCAmBmmmCBAmCmmmmBmACmmmAmmAmmBmCmCAAmmmAmAmmmm"
noncomputable def fC198a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC198b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC198c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC198 : qC198.run scC19 [] aC198 [fC198a, fC198b, fC198c] = true := by decide +kernel

noncomputable def aC199 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBAmmmmmACmmmAmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC199a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC199b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC199c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC199d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC199e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC199 : qC199.run scC19 [] aC199 [fC199a, fC199b, fC199c, fC199d, fC199e] = true := by decide +kernel

noncomputable def aC1910 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmmmmmm"
noncomputable def fC1910a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1910b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1910c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1910d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1910e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1910 : qC1910.run scC19 [] aC1910 [fC1910a, fC1910b, fC1910c, fC1910d, fC1910e] = true := by decide +kernel

noncomputable def aC1911 : Tr := tieT% scC19 5 0 "AmEmEBmBCmCDmDADCEBADCEBDAAmCmmmmmmmmADmmmmmmmmmmmm"
noncomputable def fC1911a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1911b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1911c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1911d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1911e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1911 : qC1911.run scC19 [] aC1911 [fC1911a, fC1911b, fC1911c, fC1911d, fC1911e] = true := by decide +kernel

noncomputable def aC1912 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC1912a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1912b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1912c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1912d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1912e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1912 : qC1912.run scC19 [] aC1912 [fC1912a, fC1912b, fC1912c, fC1912d, fC1912e] = true := by decide +kernel

noncomputable def aC1913 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC1913a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1913b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1913c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1913d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1913e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1913 : qC1913.run scC19 [] aC1913 [fC1913a, fC1913b, fC1913c, fC1913d, fC1913e] = true := by decide +kernel

noncomputable def aC1914 : Tr := tieT% scC19 2 0 "AmBmBABABAAmBmmBmmmmmmm"
noncomputable def fC1914a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "m")
noncomputable def fC1914b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC1914 : qC1914.run scC19 [] aC1914 [fC1914a, fC1914b] = true := by decide +kernel

noncomputable def aC1915 : Tr := tieT% scC19 3 0 "AmBmBABABAAmBmmBmmmmmmm"
noncomputable def fC1915a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "m")
noncomputable def fC1915b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC1915c : Tr × Tr := (tieT% scC19 3 5 "AmBmBABABABAq0;BmttABtmmmmAmmmmBmABtmmmmmmmmm", tieT% scC19 3 6 "m")
theorem rC1915 : qC1915.run scC19 [qC1914] aC1915 [fC1915a, fC1915b, fC1915c] = true := by decide +kernel

noncomputable def aC1916 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmABCmmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmCAAmmmAmAmmmm"
noncomputable def fC1916a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC1916b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC1916c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC1916 : qC1916.run scC19 [] aC1916 [fC1916a, fC1916b, fC1916c] = true := by decide +kernel

noncomputable def aC1917 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC1917a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1917b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1917c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1917d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1917e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1917 : qC1917.run scC19 [] aC1917 [fC1917a, fC1917b, fC1917c, fC1917d, fC1917e] = true := by decide +kernel

noncomputable def aC1918 : Tr := tieT% scC19 5 0 "AmEmEBmBCmCDmDACDEBACDEBCAAmDmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC1918a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1918b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1918c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1918d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1918e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1918 : qC1918.run scC19 [] aC1918 [fC1918a, fC1918b, fC1918c, fC1918d, fC1918e] = true := by decide +kernel

noncomputable def aC1919 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmmmmmm"
noncomputable def fC1919a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1919b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1919c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1919d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1919e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1919 : qC1919.run scC19 [] aC1919 [fC1919a, fC1919b, fC1919c, fC1919d, fC1919e] = true := by decide +kernel

noncomputable def aC1920 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmmmmmm"
noncomputable def fC1920a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1920b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1920c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1920d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1920e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1920 : qC1920.run scC19 [] aC1920 [fC1920a, fC1920b, fC1920c, fC1920d, fC1920e] = true := by decide +kernel

noncomputable def aC1921 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC1921a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC1921b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC1921c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC1921 : qC1921.run scC19 [] aC1921 [fC1921a, fC1921b, fC1921c] = true := by decide +kernel

noncomputable def aC1922 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmABmCmmmCAmmmCBAmmmmCmABmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC1922a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC1922b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC1922c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC1922 : qC1922.run scC19 [] aC1922 [fC1922a, fC1922b, fC1922c] = true := by decide +kernel

noncomputable def aC1923 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmDmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC1923a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1923b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1923c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1923d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1923e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1923 : qC1923.run scC19 [] aC1923 [fC1923a, fC1923b, fC1923c, fC1923d, fC1923e] = true := by decide +kernel

noncomputable def aC1924 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC1924a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1924b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1924c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1924d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1924e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1924 : qC1924.run scC19 [] aC1924 [fC1924a, fC1924b, fC1924c, fC1924d, fC1924e] = true := by decide +kernel

noncomputable def aC1925 : Tr := tieT% scC19 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1925a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "m")
noncomputable def fC1925b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC1925 : qC1925.run scC19 [] aC1925 [fC1925a, fC1925b] = true := by decide +kernel

noncomputable def aC1926 : Tr := tieT% scC19 3 0 "Amm"
noncomputable def fC1926a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "m")
noncomputable def fC1926b : Tr × Tr := (tieT% scC19 3 3 "Amm", tieT% scC19 3 4 "m")
noncomputable def fC1926c : Tr × Tr := (tieT% scC19 3 5 "Amm", tieT% scC19 3 6 "m")
theorem rC1926 : qC1926.run scC19 [] aC1926 [fC1926a, fC1926b, fC1926c] = true := by decide +kernel

noncomputable def aC1927 : Tr := tieT% scC19 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1927a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "m")
noncomputable def fC1927b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC1927 : qC1927.run scC19 [] aC1927 [fC1927a, fC1927b] = true := by decide +kernel

noncomputable def aC1928 : Tr := tieT% scC19 2 0 "Amm"
noncomputable def fC1928a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "m")
noncomputable def fC1928b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC1928 : qC1928.run scC19 [] aC1928 [fC1928a, fC1928b] = true := by decide +kernel

noncomputable def aC1929 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1929a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1929 : qC1929.run scC19 [] aC1929 [fC1929a] = true := by decide +kernel

noncomputable def aC1930 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1930a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1930 : qC1930.run scC19 [] aC1930 [fC1930a] = true := by decide +kernel

noncomputable def aC1931 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1931a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1931 : qC1931.run scC19 [] aC1931 [fC1931a] = true := by decide +kernel

noncomputable def aC1932 : Tr := tieT% scC19 1 0 "AmAAsAAmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAmmm0mttA0q1;m0mq2;Am0mmAmmAm0mmAmmmmmAAmmmmm"
noncomputable def fC1932a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1932 : qC1932.run scC19 [qC1929, qC1930, qC1931] aC1932 [fC1932a] = true := by decide +kernel

noncomputable def aC1933 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1933a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1933 : qC1933.run scC19 [] aC1933 [fC1933a] = true := by decide +kernel

noncomputable def aC1934 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1934a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1934 : qC1934.run scC19 [] aC1934 [fC1934a] = true := by decide +kernel

noncomputable def aC1935 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1935a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1935 : qC1935.run scC19 [] aC1935 [fC1935a] = true := by decide +kernel

noncomputable def aC1936 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1936a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1936 : qC1936.run scC19 [] aC1936 [fC1936a] = true := by decide +kernel

noncomputable def aC1937 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1937a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1937 : qC1937.run scC19 [] aC1937 [fC1937a] = true := by decide +kernel

noncomputable def aC1938 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1938a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1938 : qC1938.run scC19 [] aC1938 [fC1938a] = true := by decide +kernel

noncomputable def aC1939 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1939a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1939 : qC1939.run scC19 [] aC1939 [fC1939a] = true := by decide +kernel

noncomputable def aC1940 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1940a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1940 : qC1940.run scC19 [] aC1940 [fC1940a] = true := by decide +kernel

noncomputable def aC1941 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1941a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1941 : qC1941.run scC19 [] aC1941 [fC1941a] = true := by decide +kernel

noncomputable def aC1942 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1942a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1942 : qC1942.run scC19 [] aC1942 [fC1942a] = true := by decide +kernel

noncomputable def aC1943 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1943a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1943 : qC1943.run scC19 [] aC1943 [fC1943a] = true := by decide +kernel

noncomputable def aC1944 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1944a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1944 : qC1944.run scC19 [] aC1944 [fC1944a] = true := by decide +kernel

noncomputable def aC1945 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1945a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1945 : qC1945.run scC19 [] aC1945 [fC1945a] = true := by decide +kernel

noncomputable def aC1946 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1946a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1946 : qC1946.run scC19 [] aC1946 [fC1946a] = true := by decide +kernel

noncomputable def aC1947 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1947a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1947 : qC1947.run scC19 [] aC1947 [fC1947a] = true := by decide +kernel

noncomputable def aC1948 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1948a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1948 : qC1948.run scC19 [] aC1948 [fC1948a] = true := by decide +kernel

noncomputable def aC1949 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1949a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1949 : qC1949.run scC19 [] aC1949 [fC1949a] = true := by decide +kernel

noncomputable def aC1950 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1950a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1950 : qC1950.run scC19 [] aC1950 [fC1950a] = true := by decide +kernel

noncomputable def aC1951 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1951a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1951 : qC1951.run scC19 [] aC1951 [fC1951a] = true := by decide +kernel

noncomputable def aC1952 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1952a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1952 : qC1952.run scC19 [] aC1952 [fC1952a] = true := by decide +kernel

noncomputable def aC1953 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1953a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1953 : qC1953.run scC19 [] aC1953 [fC1953a] = true := by decide +kernel

noncomputable def aC1954 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1954a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1954 : qC1954.run scC19 [] aC1954 [fC1954a] = true := by decide +kernel

noncomputable def aC1955 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1955a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1955 : qC1955.run scC19 [] aC1955 [fC1955a] = true := by decide +kernel

noncomputable def aC1956 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1956a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1956 : qC1956.run scC19 [] aC1956 [fC1956a] = true := by decide +kernel

noncomputable def aC1957 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1957a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1957 : qC1957.run scC19 [] aC1957 [fC1957a] = true := by decide +kernel

noncomputable def aC1958 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1958a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1958 : qC1958.run scC19 [] aC1958 [fC1958a] = true := by decide +kernel

noncomputable def aC1959 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1959a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1959 : qC1959.run scC19 [] aC1959 [fC1959a] = true := by decide +kernel

noncomputable def aC1960 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1960a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1960 : qC1960.run scC19 [] aC1960 [fC1960a] = true := by decide +kernel

noncomputable def aC1961 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1961a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1961 : qC1961.run scC19 [] aC1961 [fC1961a] = true := by decide +kernel

noncomputable def aC1962 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1962a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1962 : qC1962.run scC19 [] aC1962 [fC1962a] = true := by decide +kernel

noncomputable def aC1963 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1963a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1963 : qC1963.run scC19 [] aC1963 [fC1963a] = true := by decide +kernel

noncomputable def aC1964 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1964a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1964 : qC1964.run scC19 [] aC1964 [fC1964a] = true := by decide +kernel

noncomputable def aC1965 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1965a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1965 : qC1965.run scC19 [] aC1965 [fC1965a] = true := by decide +kernel

noncomputable def aC1966 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1966a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1966 : qC1966.run scC19 [] aC1966 [fC1966a] = true := by decide +kernel

noncomputable def aC1967 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1967a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1967 : qC1967.run scC19 [] aC1967 [fC1967a] = true := by decide +kernel

noncomputable def aC1968 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1968a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1968 : qC1968.run scC19 [] aC1968 [fC1968a] = true := by decide +kernel

noncomputable def aC1969 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1969a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1969 : qC1969.run scC19 [] aC1969 [fC1969a] = true := by decide +kernel

noncomputable def aC1970 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1970a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1970 : qC1970.run scC19 [] aC1970 [fC1970a] = true := by decide +kernel

noncomputable def aC1971 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1971a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1971 : qC1971.run scC19 [] aC1971 [fC1971a] = true := by decide +kernel

noncomputable def aC1972 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1972a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1972 : qC1972.run scC19 [] aC1972 [fC1972a] = true := by decide +kernel

noncomputable def aC1973 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1973a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1973 : qC1973.run scC19 [] aC1973 [fC1973a] = true := by decide +kernel

noncomputable def aC1974 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1974a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1974 : qC1974.run scC19 [] aC1974 [fC1974a] = true := by decide +kernel

noncomputable def aC1975 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1975a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1975 : qC1975.run scC19 [] aC1975 [fC1975a] = true := by decide +kernel

noncomputable def aC1976 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1976a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1976 : qC1976.run scC19 [] aC1976 [fC1976a] = true := by decide +kernel

noncomputable def aC1977 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1977a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1977 : qC1977.run scC19 [] aC1977 [fC1977a] = true := by decide +kernel

noncomputable def aC1978 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1978a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1978 : qC1978.run scC19 [] aC1978 [fC1978a] = true := by decide +kernel

noncomputable def aC1979 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1979a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1979 : qC1979.run scC19 [] aC1979 [fC1979a] = true := by decide +kernel

noncomputable def aC1980 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1980a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1980 : qC1980.run scC19 [] aC1980 [fC1980a] = true := by decide +kernel

noncomputable def aC1981 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1981a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1981 : qC1981.run scC19 [] aC1981 [fC1981a] = true := by decide +kernel

noncomputable def aC1982 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1982a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1982 : qC1982.run scC19 [] aC1982 [fC1982a] = true := by decide +kernel

noncomputable def aC1983 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1983a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1983 : qC1983.run scC19 [] aC1983 [fC1983a] = true := by decide +kernel

noncomputable def aC1984 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1984a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1984 : qC1984.run scC19 [] aC1984 [fC1984a] = true := by decide +kernel

noncomputable def aC1985 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1985a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1985 : qC1985.run scC19 [] aC1985 [fC1985a] = true := by decide +kernel

noncomputable def aC1986 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1986a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1986 : qC1986.run scC19 [] aC1986 [fC1986a] = true := by decide +kernel

noncomputable def aC1987 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1987a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1987 : qC1987.run scC19 [] aC1987 [fC1987a] = true := by decide +kernel

noncomputable def aC1988 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1988a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1988 : qC1988.run scC19 [] aC1988 [fC1988a] = true := by decide +kernel

noncomputable def aC1989 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1989a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1989 : qC1989.run scC19 [] aC1989 [fC1989a] = true := by decide +kernel

noncomputable def aC1990 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1990a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1990 : qC1990.run scC19 [] aC1990 [fC1990a] = true := by decide +kernel

noncomputable def aC1991 : Tr := tieT% scC19 1 0 "Amm"
noncomputable def fC1991a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC1991 : qC1991.run scC19 [] aC1991 [fC1991a] = true := by decide +kernel

noncomputable def aC1992 : Tr := tieT% scC19 5 0 "Amm"
noncomputable def fC1992a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1992b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1992c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1992d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1992e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1992 : qC1992.run scC19 [] aC1992 [fC1992a, fC1992b, fC1992c, fC1992d, fC1992e] = true := by decide +kernel

noncomputable def aC1993 : Tr := tieT% scC19 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1993a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "EmEmm")
noncomputable def fC1993b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1993c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1993d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1993e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1993 : qC1993.run scC19 [] aC1993 [fC1993a, fC1993b, fC1993c, fC1993d, fC1993e] = true := by decide +kernel

noncomputable def aC1994 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC1994a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1994b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1994c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1994d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1994e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1994 : qC1994.run scC19 [] aC1994 [fC1994a, fC1994b, fC1994c, fC1994d, fC1994e] = true := by decide +kernel

noncomputable def aC1995 : Tr := tieT% scC19 5 0 "Amm"
noncomputable def fC1995a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1995b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1995c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1995d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1995e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1995 : qC1995.run scC19 [] aC1995 [fC1995a, fC1995b, fC1995c, fC1995d, fC1995e] = true := by decide +kernel

noncomputable def aC1996 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADECBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1996a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "DmDmm")
noncomputable def fC1996b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1996c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1996d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1996e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1996 : qC1996.run scC19 [] aC1996 [fC1996a, fC1996b, fC1996c, fC1996d, fC1996e] = true := by decide +kernel

noncomputable def aC1997 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1997a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1997b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1997c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1997d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1997e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1997 : qC1997.run scC19 [] aC1997 [fC1997a, fC1997b, fC1997c, fC1997d, fC1997e] = true := by decide +kernel

noncomputable def aC1998 : Tr := tieT% scC19 5 0 "Amm"
noncomputable def fC1998a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC1998b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1998c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1998d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1998e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1998 : qC1998.run scC19 [] aC1998 [fC1998a, fC1998b, fC1998c, fC1998d, fC1998e] = true := by decide +kernel

noncomputable def aC1999 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmACmmmmmmmBmCmEmmmmmm"
noncomputable def fC1999a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC1999b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC1999c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC1999d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC1999e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC1999 : qC1999.run scC19 [] aC1999 [fC1999a, fC1999b, fC1999c, fC1999d, fC1999e] = true := by decide +kernel

noncomputable def aC19100 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmEmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC19100a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19100b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19100c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19100d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19100e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19100 : qC19100.run scC19 [] aC19100 [fC19100a, fC19100b, fC19100c, fC19100d, fC19100e] = true := by decide +kernel

noncomputable def aC19101 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmABCmmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC19101a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC19101b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC19101c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC19101 : qC19101.run scC19 [] aC19101 [fC19101a, fC19101b, fC19101c] = true := by decide +kernel

noncomputable def aC19102 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmCAmBmmBmmABCmmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmCAAmmmAmAmmmm"
noncomputable def fC19102a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC19102b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC19102c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC19102 : qC19102.run scC19 [] aC19102 [fC19102a, fC19102b, fC19102c] = true := by decide +kernel

noncomputable def aC19103 : Tr := tieT% scC19 5 0 "AmEmEBmBCmCDmDACDEBACDEBCAAmDmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC19103a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC19103b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19103c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19103d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19103e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19103 : qC19103.run scC19 [] aC19103 [fC19103a, fC19103b, fC19103c, fC19103d, fC19103e] = true := by decide +kernel

noncomputable def aC19104 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmEmmmmmmmmACmmmmmmmmmmmm"
noncomputable def fC19104a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19104b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19104c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19104d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19104e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19104 : qC19104.run scC19 [] aC19104 [fC19104a, fC19104b, fC19104c, fC19104d, fC19104e] = true := by decide +kernel

noncomputable def aC19105 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC19105a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC19105b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19105c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19105d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19105e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19105 : qC19105.run scC19 [] aC19105 [fC19105a, fC19105b, fC19105c, fC19105d, fC19105e] = true := by decide +kernel

noncomputable def aC19106 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmEmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC19106a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19106b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19106c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19106d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19106e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19106 : qC19106.run scC19 [] aC19106 [fC19106a, fC19106b, fC19106c, fC19106d, fC19106e] = true := by decide +kernel

noncomputable def aC19107 : Tr := tieT% scC19 2 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBABmmmAmBmmm"
noncomputable def fC19107a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "BmBmm")
noncomputable def fC19107b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC19107 : qC19107.run scC19 [] aC19107 [fC19107a, fC19107b] = true := by decide +kernel

noncomputable def aC19108 : Tr := tieT% scC19 1 0 "AmAAAAmAmmmmm"
noncomputable def fC19108a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC19108 : qC19108.run scC19 [] aC19108 [fC19108a] = true := by decide +kernel

noncomputable def aC19109 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBABmmmAmBmmm"
noncomputable def fC19109a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC19109b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC19109c : Tr × Tr := (tieT% scC19 3 5 "AmBAABmBmBmABmAq0;ABmtBmtmAtmAmmmtAmmmmmmmBABABABAq0;BABttmABtmAmmmmtAmmmttmmmmttABtBAAmmmmAmmmABmmmABBAmmmAtmmmmAAmtmmmAq1;ABtBtmABtmAmmmmmtAmmmmmBmABtBAAmmmmAmmmABmmmAmmBmABBAAmmmmmBmAmmAmmBmABBAAmmmmmBmBmmm", tieT% scC19 3 6 "m")
theorem rC19109 : qC19109.run scC19 [qC19107, qC19108] aC19109 [fC19109a, fC19109b, fC19109c] = true := by decide +kernel

noncomputable def aC19110 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBAmCmmCmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC19110a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC19110b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC19110c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC19110 : qC19110.run scC19 [] aC19110 [fC19110a, fC19110b, fC19110c] = true := by decide +kernel

noncomputable def aC19111 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC19111a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC19111b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19111c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19111d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19111e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19111 : qC19111.run scC19 [] aC19111 [fC19111a, fC19111b, fC19111c, fC19111d, fC19111e] = true := by decide +kernel

noncomputable def aC19112 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC19112a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19112b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19112c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19112d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19112e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19112 : qC19112.run scC19 [] aC19112 [fC19112a, fC19112b, fC19112c, fC19112d, fC19112e] = true := by decide +kernel

noncomputable def aC19113 : Tr := tieT% scC19 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC19113a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "m")
noncomputable def fC19113b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC19113 : qC19113.run scC19 [] aC19113 [fC19113a, fC19113b] = true := by decide +kernel

noncomputable def aC19114 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmEmEEEEDmDDDDmmmmmmmmmmmmBCDmDCmAABDCmBDCmAAmDmmmmmmmmmmCDDmEmEAAEBCDmBCDmEAAmDmCmmmmmmmmmmmmDEEmACDEmBACDEmBAAmDmmmmmmmmmmmEADCEBADCEBDAAmCEBmmmmACmmmAmAmmmmmmADmmmmmmmEmDmmmmmm"
noncomputable def fC19114a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC19114b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19114c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19114d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19114e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19114 : qC19114.run scC19 [] aC19114 [fC19114a, fC19114b, fC19114c, fC19114d, fC19114e] = true := by decide +kernel

noncomputable def aC19115 : Tr := tieT% scC19 5 0 "Amm"
noncomputable def fC19115a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19115b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19115c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19115d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19115e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19115 : qC19115.run scC19 [] aC19115 [fC19115a, fC19115b, fC19115c, fC19115d, fC19115e] = true := by decide +kernel

noncomputable def aC19116 : Tr := tieT% scC19 2 0 "AmBmBABABAAmBmmBmmmmmmm"
noncomputable def fC19116a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "m")
noncomputable def fC19116b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC19116 : qC19116.run scC19 [] aC19116 [fC19116a, fC19116b] = true := by decide +kernel

noncomputable def aC19117 : Tr := tieT% scC19 5 0 "AmBAABmBmBmAAmBmCmCCCCEmEEEEmmmmmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDBmmmmACmmmAmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC19117a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "BmBmm")
noncomputable def fC19117b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19117c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19117d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19117e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19117 : qC19117.run scC19 [] aC19117 [fC19117a, fC19117b, fC19117c, fC19117d, fC19117e] = true := by decide +kernel

noncomputable def aC19118 : Tr := tieT% scC19 5 0 "Amm"
noncomputable def fC19118a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19118b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19118c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19118d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19118e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19118 : qC19118.run scC19 [] aC19118 [fC19118a, fC19118b, fC19118c, fC19118d, fC19118e] = true := by decide +kernel

noncomputable def aC19119 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmmmmmmmmmmm"
noncomputable def fC19119a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19119b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19119c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19119d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19119e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19119 : qC19119.run scC19 [] aC19119 [fC19119a, fC19119b, fC19119c, fC19119d, fC19119e] = true := by decide +kernel

noncomputable def aC19120 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmDmmmmmmmmmmmmmmmmmm"
noncomputable def fC19120a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19120b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19120c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19120d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19120e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19120 : qC19120.run scC19 [] aC19120 [fC19120a, fC19120b, fC19120c, fC19120d, fC19120e] = true := by decide +kernel

noncomputable def aC19121 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmmmmmm"
noncomputable def fC19121a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19121b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19121c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19121d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19121e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19121 : qC19121.run scC19 [] aC19121 [fC19121a, fC19121b, fC19121c, fC19121d, fC19121e] = true := by decide +kernel

noncomputable def aC19122 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC19122a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19122b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19122c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19122d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19122e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19122 : qC19122.run scC19 [] aC19122 [fC19122a, fC19122b, fC19122c, fC19122d, fC19122e] = true := by decide +kernel

noncomputable def aC19123 : Tr := tieT% scC19 2 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBABmmmAmBmmm"
noncomputable def fC19123a : Tr × Tr := (tieT% scC19 2 1 "m", tieT% scC19 2 2 "BmBmm")
noncomputable def fC19123b : Tr × Tr := (tieT% scC19 2 3 "m", tieT% scC19 2 4 "m")
theorem rC19123 : qC19123.run scC19 [] aC19123 [fC19123a, fC19123b] = true := by decide +kernel

noncomputable def aC19124 : Tr := tieT% scC19 1 0 "AmAAAAmAmmmmm"
noncomputable def fC19124a : Tr × Tr := (tieT% scC19 1 1 "m", tieT% scC19 1 2 "m")
theorem rC19124 : qC19124.run scC19 [] aC19124 [fC19124a] = true := by decide +kernel

noncomputable def aC19125 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmABmmmAmmBmBABmmmAmBmmm"
noncomputable def fC19125a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC19125b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC19125c : Tr × Tr := (tieT% scC19 3 5 "AmBAABmBmBmABmAq0;ABmtBmtmAtmAmmmtAmmmmmmmBABABABAq0;BABttmABtmAmmmmtAmmmttmmmmttABtBAAmmmmAmmmABmmmABBAmmmAtmmmmAAmtmmmAq1;ABtBtmABtmAmmmmmtAmmmmmBmABtBAAmmmmAmmmABmmmAmmBmABBAAmmmmmBmAmmAmmBmABBAAmmmmmBmBmmm", tieT% scC19 3 6 "m")
theorem rC19125 : qC19125.run scC19 [qC19123, qC19124] aC19125 [fC19125a, fC19125b, fC19125c] = true := by decide +kernel

noncomputable def aC19126 : Tr := tieT% scC19 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmCAmBmmBmmABmCmmmCAmmmCBAmmmmCmABmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC19126a : Tr × Tr := (tieT% scC19 3 1 "m", tieT% scC19 3 2 "BmBmm")
noncomputable def fC19126b : Tr × Tr := (tieT% scC19 3 3 "m", tieT% scC19 3 4 "m")
noncomputable def fC19126c : Tr × Tr := (tieT% scC19 3 5 "m", tieT% scC19 3 6 "m")
theorem rC19126 : qC19126.run scC19 [] aC19126 [fC19126a, fC19126b, fC19126c] = true := by decide +kernel

noncomputable def aC19127 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC19127a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19127b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19127c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19127d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19127e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19127 : qC19127.run scC19 [] aC19127 [fC19127a, fC19127b, fC19127c, fC19127d, fC19127e] = true := by decide +kernel

noncomputable def aC19128 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC19128a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19128b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19128c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19128d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19128e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19128 : qC19128.run scC19 [] aC19128 [fC19128a, fC19128b, fC19128c, fC19128d, fC19128e] = true := by decide +kernel

noncomputable def aC19129 : Tr := tieT% scC19 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC19129a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19129b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19129c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19129d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19129e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19129 : qC19129.run scC19 [] aC19129 [fC19129a, fC19129b, fC19129c, fC19129d, fC19129e] = true := by decide +kernel

noncomputable def aC19130 : Tr := tieT% scC19 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmmmmmm"
noncomputable def fC19130a : Tr × Tr := (tieT% scC19 5 1 "m", tieT% scC19 5 2 "m")
noncomputable def fC19130b : Tr × Tr := (tieT% scC19 5 3 "m", tieT% scC19 5 4 "m")
noncomputable def fC19130c : Tr × Tr := (tieT% scC19 5 5 "m", tieT% scC19 5 6 "m")
noncomputable def fC19130d : Tr × Tr := (tieT% scC19 5 7 "m", tieT% scC19 5 8 "m")
noncomputable def fC19130e : Tr × Tr := (tieT% scC19 5 9 "m", tieT% scC19 5 10 "m")
theorem rC19130 : qC19130.run scC19 [] aC19130 [fC19130a, fC19130b, fC19130c, fC19130d, fC19130e] = true := by decide +kernel

noncomputable def tC190 : Tr := srch% scC19 nC190 "tstttttt1zz13mmz1m02mmz1m0mtzm1m0mtmm1ttmm3mmt0mm0mmt1t31mm2mm31m0mm21mm0mm0t0mmtm3mmt0mm3m2mm131tmt31mmmtttttt31mmmmmmmmm0tmtmttmmmtm31tmtm31mmmtm0m3m2mm2tm0mm0mm2t1m02mmm13tmtmm2mm00mm3tm1mmm1tm23tmtmmmtmtmm0tmtmttmmmtm3m21mmtm1mm0t033mmm3m2mm303mmtm3mm020mm1mm2mm1t3m2mm3t3mm3tm3mm2m1mm2mmtm0mtm3mmttmt1tm3mm0mm131m0mm2tmm1mm0tm3mm0mmt0t1t30mm2m1mm3m2mmt3mmm13m20mmm3m2mmt2mm0mm1t31m0mm21mm1m0mm31m00mm3mm21m0mm1tmtmm0mm0t3m2mm303mmm0m2mmt3m2mm03m2mmmtttm0mtm2m1mmtt02m10m1t2m0mtm2m1mmtt2mt0m1tt2mmmmmmmmtmtmmm12tm1mmt1mmtttt02m1t2m1mmmmm1mmmmm0mt2m1mmtt1mmmm02mmm02tm0mm1mmmtt020tmttmmmm10mm02mmm2m1mm020tmmtm2mm10mm0mm12mmm0t2t0m2mm0m2mm10tmmm0mtmmt20mttttmmmmm1t0tttmmmmmmtttt0mmmmmm20mm1mm1t2tmmmtt2mmmmtmmsttt131m0tmmtm3m2mmt212mmm1m0mm123mm3mm202mmm0m3mm0t0230mmmm3mm033mm2mm3m2mmt3m2mm3m2m1mm1230tt1231mmmm3mmmm31ttm31mmmm0t3mmmtt3mm31mm2mm31m0mm21m0m3m2mmtmt0mmmt2tm1mm0mtm3mm21m0mtmt32tmmmmm1m0m3m1mm1tt3m2mmmm0tt3mmmm3ttm2m1mm2tmt1mmm1mmtmm1tt1m0mmmm0ttmmm3tmm21mtm0mm1m0mm00tt233mmmm3mm1mmt330mtmmm123mm10m3mmmm33t0mtm3mmt0m30mm2m1mmm20mtmtmmtmt1m0mmm20m32m1mmm1t13m2mmmt0m1mmmtmtmm3tt3mm33m2mm2m1m0m3mmt3012mmmm2m1mm32mm12m3mmm12t32mmm3tmmmtmtm31mm2mm0mttm3mm3mm1t31tmm0mtmm21tmm0mtmm1m0mtmm31tmm0tmm3m2mm21t3mm2mm0tmmtmm1tmm0tmm3mm0t30mm20mm0mm0t13mmm3m2mm3m20mm1mmt3tt32m1mm232mmm1mm3m0mmtt3m2m1m0mm3mmm2t2m1tmmmtt32m1m0mm2m1mmmm13t1m0tmmmtmm2t1tmmmtt1mmmmt1mmm03tmttmmm0ttmmmm3mmt3m2m1m0m3m2mmt3m2m1m0mm3m2m1mmt1t231tm3mm0tmm30mm2mm12tmmm0tmmt3mm3m2mm1tmm0m3mm301tmtmm3mmt231mmmm31mm2mm2123mmm023mmmt2mm3mm13mm0m3m2mm0t033mm2m1mm3t3mm0mm2tmm1tmm3mm303mmtm3mm20mtmm10mtmm0mmt3tmm021mm1tmmtmm3mm3t0mmt0mm3mm2t2mmm01tm1mmtmmtmm1t31m0mt3m2mm1mm21m0m23tmmmtmm01mm3m2mmt31m0mt3mmm21m0mt3mmm1m0m3mtmm2313mm0mm1m0mm01mmm003tmmt2mm12mmmt13t3mm0mm22mmtmmmt3t2mmm2tmm1tmmm3m2mmt33tmmt2mm2m1mm22mtm3mm1t1mm3mm0t2mm1mmtmm3tt3m1mm0mm3m2mm230mmtmm1t1m3mm1mm0t3mmm2m0mmtttt0131mm20mmm3m2mmttt3m0mmmm2mm131m0mm21mm0mm03m2mm3m02mmm131tmmt0tmm3mm0m3tmtmm2mm21tmm0tmmtmm1ttmmm0tmmtm3m2mm030tmmm0tmm2tmm1mm02mtmmm1t31tm3m2mmt0mm0mm2t1m0mm1m0mmt0mm1m0mm30t13mm3mm1m3mm23tmmtmmm21t3mmm0tmmtm3mm1t3mmm0tmmtmm0t3tmm20mmtmm30tmmtm0mm20tmmm10mm0mmt03tmt3mmm2tmm1mmm3tmm2m1m0mmt1t31tm3mm0t3mmm3t1mmtt1mmmmt21mm0mmtt2mmmm201t3mmmtmmt321mmm2mm3t2mmmttmmm01tm3mmtmmt3mmtt3mmmm2313mtmm0tmtmmt3mm230mmmm1tmm0tmmt3mmmt1m0mt3mm2mm1m0tmm3m2mm0t30tmmt3mm0mm20mt1mmtt2mmmm10mt3mmtmm0mtmt3mmm03tmm2m1mm3tmm2tmm1tmmmt3t3mm2mm12t2mm0mmtmm0tmmm3t3m2m0mmt3m2mmm2t32mm2mmt32mmmm01t1m3mmt0mmmtmtmmt3mm0mmt0131m0mt3m20mmm3m2mm201mm3tm2mmtmm01mmt3mm3mm30mtmm20mtmm10mtmm0mm03t3mm3m2mm2tm32mmm1tmmtmmt03mmm3m2mm1313mmt0mt3mmm0mm2t1mt0m32mmmm1m0mmt1m0mt3mmm1m0mm0tt30mm20mm10mmm3m2mm3m12mmm3t3m1mm1mm2t30mmm32mmm1t1mm3mm0t0mmmt3mm3mmtt020tmt2mmmtmtmm1t0mm0mm0tmmtmmt02mmm12mmm02t0mm0m2mm1t0mm01mmmt0mm0mmt2m0mm2m1mm0t20mtmm10mm0mm20tmmtmm1t0mmm0mmt2m1mmt02mmm2mm"
theorem cC190 : scC19.run [] [] tC190 nC190 = true := by decide +kernel

noncomputable def tC191 : Tr := srch% scC19 nC191 "stttttmtm0mmt1t3mm30mm2m0mm0tm10mmmtm3mm01t231mmm0mm3m2mmt3m2mm3mmt3mm1mmttt13m2mm03mm3m2mm130mm21mmm01mm0mm01301mmm201mmm01mmm10m3mmm3m2mtm1mm01t301mmtmt3mmm20m32mmm1m0mtmtmm3013mtmmmtmm201mmm01mmmt03mm3m12tmmmm30mm20mm0mmt13m2mmm13tmt0mm3mm2mmmt0t13t01t3mm3mm23mmm3mm13mm0tmm30mm20mmtmm2t0123mmm2mmm13mm0m231mmm3mmt13mm0mm01mtmm3mmt30mm02mm2mm103m2mm3tm3mm2tmmm0mm1t2301tm3mmtmmt30mm20mm0mm3mmt01mm231mmm3mm01mm3mm01tmmtmmt3mmm313mm03mmt2mm30mmm2013mmm2mm013mm3mmt3mm3mmt3t0m0m3mm0mm2t0m3mm0mmt10m0mm0mm10mm0mm30m0mm02m1mm2m1mmtt3ttmmm2m0tmmm3tmm12tmmm0mm3tt3mm3m2mm3tmm2m1mm2t0tmmmt30mmm2m31mmm0t13mm0mm13m2m1mmtm0mmtm3mmt013t01mm3tmm21mmm1m0m0mm21tmm0mt3tmmm32mm2mmt0m23mmm1m0m3m2mmt03mm23tmmm1mm03m2mm133mm2m3mmm3t0mm1tmmm02ttmm3t1mm1mmm1t0mm1mmtm0mmt2mmt1mmm0130t12mmm13mmmtm3mm201tmmtmmtmm0t1mm1mmtmm01t3mm2mmm3m2m1mm1t3t1mm3mm22mm3mm31mm21mm0mm0t0mm3mmt2mm3m2mmtt01t301tmmtmmt3m2mm3mm201tmmtmmt3mmt3mmm01mmtmm301mmtmm21m0mt2mm2mm0mmt013m2mmm3tmtmm2tmm1tmmm02mm3m2tmm1mmt3tm3mm2tmm1m0mt1mm2mm3t3mm3mm12t0mm2mmtm0mm0tmmm01t301mmm201mmtmmt1m0mm0mm301mmm201mmm0mmt3t0mmm02mm12mmm30mm2m0mmt3m2tmm01tmmmtmm13tmm2tmmm0mt1mm3mmt1t2301mmm01mmm0mm31m0mm20mm0mm0t30mm0m2mm10m3mmmt23mm1m0mt3m2mm3m2mm13m2mm0m2mm0123t0mm1m0mmt0mm0mmt0mm0mmt30mm2m0mm03mm3mmt23mm01mmm3m2m0mmtttttm1mmt1t3m21mmm313tmm2mtmtmm0tmtmmm21m02tmmmtm23mmm1mm0tm30mmmtm3m2mm1t231m0m3m2tmmm1m0m321mtmtmmm2t1tmm0mmtt1m0mmmmtmt1mmm1m0mm31m0mm2t1mmmt0mmm0t30mm0m2mmt0m3mmmt3tm3mm12t2mmmm0tm0m13mmmtm3mm3t3m2m1m0mmtt1m0mm0mmm2t32m1mmmtt30mmmmm1t31mm2mmtt1m3m2mm1mmm0t30mtm0mm0m12mmmtt0m3m2mm0m1mmmt3m2tm3mm1m0mm3t1mm0t1mmmm12t2m31mmm31m0mmm31m0mm21mmm0t130mmmm0t3mmm3tm0mm2mmt3m2mm3m2tm3m1mm1m0mmttt13m2mm0mstt0m0mmmmttttt0q0;q1;00m4m2mm4m3m2m1m0m2mm00mm02mmm0m2mm0mmmm13mm0mt3m1mmm13m2mm0m2mm1t31mm20mmm31m0mm21m0mm1m0mm0t3m2mm3m2mmt3mm3m2mmtt1t301t3mm3mm3mmtm3mm201mmm13mm0tmm3mm31m0m3tmm21mmm21m0mm1m0mtmm0t30mm20mmm30mtmm20mm0mm03tm3mm1tm2mmmtmm1t23t01mm231mmmm1m0mmt1m0m23mmm1m0mmt1m0m3mm1mm23013mmmm1m0mm13mm0mm0tt30mm20m2mm0mm3m2mm03m2mm3m2mmt3t2mmm02tmm1mmm33mm22mm1mmt13t01mmm1m0mm21tmm0mtmmt1m0mm1m0mm03t0mmm02mm2m1mm3tmm2mt1mmt1m0mm1mm131tmm0tmmtm3mm21tmm0tmmm1tmm0tmmtmm030mm20mm0mmt3m2m1mm2m1mmtt1t31tmm0mt31mmmtttttt3mmmmmmmm21m0mtmm1m0mtmm31m0mm21m0mtmm1m0mm0t30mtmtmm20mm10mm0mm30mm20mm10mm0mmt23tmmtmm1m0mm3tm3mm2tmm1m0mm1t3t1m0mm1mm21m0mtmmt1m0mm1mm31m0mm21m0mm1m0mm0t30mm2tmm0mm3m2m1mmt3m2m1m0mmt13m2mm0mm3m12mm0mmt1t31m0mm21m0mm1m0mm31m0mm20mm1mm0t23m0mm0mm23mm1mmt3m2m1m0mtm1mm3m2m0mtmm1t31m0mm20mm1m0mm31m0mm20mm1mm0t3m2mm23mmmt3m12mm0mm3m2m1m0mmttt0t2mm2mmmt02tmmt1mm1mmtmm01t20mm01mmm20mmtmmtmmt2m0mmmt0t20mtmm10tmmmm2tmm10tmmm0mmttmt2mmmt2mm2mm0t2m1mm2tmm10mmmt2mm2m0mmtt0t2tmm10mmm2m1mmt0mm2mm02tmm1tmmmt2mm1mmt02m1mmtmm02m1mm2mm"
theorem cC191 : scC19.run [] [qC190, qC191] tC191 nC191 = true := by decide +kernel

end AK
