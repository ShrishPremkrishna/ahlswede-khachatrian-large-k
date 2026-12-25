import Cert.TC180

/-! # The search tree of box C18, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC180 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC180a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC180b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC180c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC180d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC180e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC180 : qC180.run scC18 [] aC180 [fC180a, fC180b, fC180c, fC180d, fC180e] = true := by decide +kernel

noncomputable def aC181 : Tr := tieT% scC18 5 0 "AmBmBCmCEmEDmDAECDBAECDBEAAmCmmmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC181a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC181b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC181c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC181d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC181e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC181 : qC181.run scC18 [] aC181 [fC181a, fC181b, fC181c, fC181d, fC181e] = true := by decide +kernel

noncomputable def aC182 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC182a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC182b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC182c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC182d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC182e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC182 : qC182.run scC18 [] aC182 [fC182a, fC182b, fC182c, fC182d, fC182e] = true := by decide +kernel

noncomputable def aC183 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC183a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC183b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC183c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC183d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC183e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC183 : qC183.run scC18 [] aC183 [fC183a, fC183b, fC183c, fC183d, fC183e] = true := by decide +kernel

noncomputable def aC184 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEAABDECmBDCmEAAmmmmmmmmmmmmmCDDmAABCDmBCDmAAmmmmmmmmmDEEmACEmDBACEmDBAAmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC184a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC184b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC184c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC184d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC184e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC184 : qC184.run scC18 [] aC184 [fC184a, fC184b, fC184c, fC184d, fC184e] = true := by decide +kernel

noncomputable def aC185 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABCmmCmAmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmAmAmmmm"
noncomputable def fC185a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC185b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC185c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC185 : qC185.run scC18 [] aC185 [fC185a, fC185b, fC185c] = true := by decide +kernel

noncomputable def aC186 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC186a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC186b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC186c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC186d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC186e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC186 : qC186.run scC18 [] aC186 [fC186a, fC186b, fC186c, fC186d, fC186e] = true := by decide +kernel

noncomputable def aC187 : Tr := tieT% scC18 5 0 "AmBmBCmCEmEDmDAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC187a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC187b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC187c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC187d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC187e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC187 : qC187.run scC18 [] aC187 [fC187a, fC187b, fC187c, fC187d, fC187e] = true := by decide +kernel

noncomputable def aC188 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC188a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC188b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC188c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC188d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC188e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC188 : qC188.run scC18 [] aC188 [fC188a, fC188b, fC188c, fC188d, fC188e] = true := by decide +kernel

noncomputable def aC189 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC189a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC189b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC189c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC189d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC189e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC189 : qC189.run scC18 [] aC189 [fC189a, fC189b, fC189c, fC189d, fC189e] = true := by decide +kernel

noncomputable def aC1810 : Tr := tieT% scC18 5 0 "AmBmBDmDEmECmCACDEBACEDBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1810a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1810b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1810c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1810d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1810e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1810 : qC1810.run scC18 [] aC1810 [fC1810a, fC1810b, fC1810c, fC1810d, fC1810e] = true := by decide +kernel

noncomputable def aC1811 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEACDEBACEDBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1811a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1811b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1811c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1811d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1811e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1811 : qC1811.run scC18 [] aC1811 [fC1811a, fC1811b, fC1811c, fC1811d, fC1811e] = true := by decide +kernel

noncomputable def aC1812 : Tr := tieT% scC18 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1812a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1812b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1812 : qC1812.run scC18 [] aC1812 [fC1812a, fC1812b] = true := by decide +kernel

noncomputable def aC1813 : Tr := tieT% scC18 3 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1813a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "m")
noncomputable def fC1813b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1813c : Tr × Tr := (tieT% scC18 3 5 "AmBmBABABABAq0;Bmtmmmmmmmmm", tieT% scC18 3 6 "m")
theorem rC1813 : qC1813.run scC18 [qC1812] aC1813 [fC1813a, fC1813b, fC1813c] = true := by decide +kernel

noncomputable def aC1814 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCAABCmCmCmBAAmBmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmACmmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1814a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC1814b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1814c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC1814 : qC1814.run scC18 [] aC1814 [fC1814a, fC1814b, fC1814c] = true := by decide +kernel

noncomputable def aC1815 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEAABDECmBDCmEAAmmmmmmmmmmmmmCDDmAABCDmBCDmAAmmmmmmmmmDEEmADCEmBACEmDBAAmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1815a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC1815b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1815c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1815d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1815e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1815 : qC1815.run scC18 [] aC1815 [fC1815a, fC1815b, fC1815c, fC1815d, fC1815e] = true := by decide +kernel

noncomputable def aC1816 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEAABDECmDCmBEAAmmmmmmmmmmmmmCDDmAABCDmBCDmAAmmmmmmmmmDEEmACEmDBACEmDBAAmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1816a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC1816b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1816c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1816d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1816e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1816 : qC1816.run scC18 [] aC1816 [fC1816a, fC1816b, fC1816c, fC1816d, fC1816e] = true := by decide +kernel

noncomputable def aC1817 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADECBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1817a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1817b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1817c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1817d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1817e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1817 : qC1817.run scC18 [] aC1817 [fC1817a, fC1817b, fC1817c, fC1817d, fC1817e] = true := by decide +kernel

noncomputable def aC1818 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADECBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1818a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1818b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1818c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1818d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1818e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1818 : qC1818.run scC18 [] aC1818 [fC1818a, fC1818b, fC1818c, fC1818d, fC1818e] = true := by decide +kernel

noncomputable def aC1819 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1819a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "CmCmm")
noncomputable def fC1819b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1819c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC1819 : qC1819.run scC18 [] aC1819 [fC1819a, fC1819b, fC1819c] = true := by decide +kernel

noncomputable def aC1820 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1820a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC1820b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1820c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC1820 : qC1820.run scC18 [] aC1820 [fC1820a, fC1820b, fC1820c] = true := by decide +kernel

noncomputable def aC1821 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1821a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1821b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1821c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1821d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1821e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1821 : qC1821.run scC18 [] aC1821 [fC1821a, fC1821b, fC1821c, fC1821d, fC1821e] = true := by decide +kernel

noncomputable def aC1822 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1822a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1822b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1822c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1822d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1822e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1822 : qC1822.run scC18 [] aC1822 [fC1822a, fC1822b, fC1822c, fC1822d, fC1822e] = true := by decide +kernel

noncomputable def aC1823 : Tr := tieT% scC18 2 0 "Amm"
noncomputable def fC1823a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1823b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1823 : qC1823.run scC18 [] aC1823 [fC1823a, fC1823b] = true := by decide +kernel

noncomputable def aC1824 : Tr := tieT% scC18 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1824a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1824b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1824 : qC1824.run scC18 [] aC1824 [fC1824a, fC1824b] = true := by decide +kernel

noncomputable def aC1825 : Tr := tieT% scC18 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1825a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1825b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1825 : qC1825.run scC18 [] aC1825 [fC1825a, fC1825b] = true := by decide +kernel

noncomputable def aC1826 : Tr := tieT% scC18 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1826a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1826b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1826 : qC1826.run scC18 [] aC1826 [fC1826a, fC1826b] = true := by decide +kernel

noncomputable def aC1827 : Tr := tieT% scC18 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1827a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1827b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1827 : qC1827.run scC18 [] aC1827 [fC1827a, fC1827b] = true := by decide +kernel

noncomputable def aC1828 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1828a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1828 : qC1828.run scC18 [] aC1828 [fC1828a] = true := by decide +kernel

noncomputable def aC1829 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1829a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1829 : qC1829.run scC18 [] aC1829 [fC1829a] = true := by decide +kernel

noncomputable def aC1830 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1830a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1830 : qC1830.run scC18 [] aC1830 [fC1830a] = true := by decide +kernel

noncomputable def aC1831 : Tr := tieT% scC18 1 0 "AmAAsAAmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAmmm0mttA0q1;m0mq2;Am0mmAmmAm0mmAmmmmmAAmmmmm"
noncomputable def fC1831a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1831 : qC1831.run scC18 [qC1828, qC1829, qC1830] aC1831 [fC1831a] = true := by decide +kernel

noncomputable def aC1832 : Tr := tieT% scC18 2 0 "Amm"
noncomputable def fC1832a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1832b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1832 : qC1832.run scC18 [] aC1832 [fC1832a, fC1832b] = true := by decide +kernel

noncomputable def aC1833 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1833a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1833 : qC1833.run scC18 [] aC1833 [fC1833a] = true := by decide +kernel

noncomputable def aC1834 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1834a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1834 : qC1834.run scC18 [] aC1834 [fC1834a] = true := by decide +kernel

noncomputable def aC1835 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1835a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1835 : qC1835.run scC18 [] aC1835 [fC1835a] = true := by decide +kernel

noncomputable def aC1836 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1836a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1836 : qC1836.run scC18 [] aC1836 [fC1836a] = true := by decide +kernel

noncomputable def aC1837 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1837a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1837 : qC1837.run scC18 [] aC1837 [fC1837a] = true := by decide +kernel

noncomputable def aC1838 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1838a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1838 : qC1838.run scC18 [] aC1838 [fC1838a] = true := by decide +kernel

noncomputable def aC1839 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1839a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1839 : qC1839.run scC18 [] aC1839 [fC1839a] = true := by decide +kernel

noncomputable def aC1840 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1840a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1840 : qC1840.run scC18 [] aC1840 [fC1840a] = true := by decide +kernel

noncomputable def aC1841 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1841a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1841 : qC1841.run scC18 [] aC1841 [fC1841a] = true := by decide +kernel

noncomputable def aC1842 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1842a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1842 : qC1842.run scC18 [] aC1842 [fC1842a] = true := by decide +kernel

noncomputable def aC1843 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1843a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1843 : qC1843.run scC18 [] aC1843 [fC1843a] = true := by decide +kernel

noncomputable def aC1844 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1844a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1844 : qC1844.run scC18 [] aC1844 [fC1844a] = true := by decide +kernel

noncomputable def aC1845 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1845a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1845 : qC1845.run scC18 [] aC1845 [fC1845a] = true := by decide +kernel

noncomputable def aC1846 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1846a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1846 : qC1846.run scC18 [] aC1846 [fC1846a] = true := by decide +kernel

noncomputable def aC1847 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1847a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1847 : qC1847.run scC18 [] aC1847 [fC1847a] = true := by decide +kernel

noncomputable def aC1848 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1848a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1848 : qC1848.run scC18 [] aC1848 [fC1848a] = true := by decide +kernel

noncomputable def aC1849 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1849a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1849 : qC1849.run scC18 [] aC1849 [fC1849a] = true := by decide +kernel

noncomputable def aC1850 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1850a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1850 : qC1850.run scC18 [] aC1850 [fC1850a] = true := by decide +kernel

noncomputable def aC1851 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1851a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1851 : qC1851.run scC18 [] aC1851 [fC1851a] = true := by decide +kernel

noncomputable def aC1852 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1852a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1852 : qC1852.run scC18 [] aC1852 [fC1852a] = true := by decide +kernel

noncomputable def aC1853 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1853a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1853 : qC1853.run scC18 [] aC1853 [fC1853a] = true := by decide +kernel

noncomputable def aC1854 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1854a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1854 : qC1854.run scC18 [] aC1854 [fC1854a] = true := by decide +kernel

noncomputable def aC1855 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1855a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1855 : qC1855.run scC18 [] aC1855 [fC1855a] = true := by decide +kernel

noncomputable def aC1856 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1856a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1856 : qC1856.run scC18 [] aC1856 [fC1856a] = true := by decide +kernel

noncomputable def aC1857 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1857a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1857 : qC1857.run scC18 [] aC1857 [fC1857a] = true := by decide +kernel

noncomputable def aC1858 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1858a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1858 : qC1858.run scC18 [] aC1858 [fC1858a] = true := by decide +kernel

noncomputable def aC1859 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1859a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1859 : qC1859.run scC18 [] aC1859 [fC1859a] = true := by decide +kernel

noncomputable def aC1860 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1860a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1860 : qC1860.run scC18 [] aC1860 [fC1860a] = true := by decide +kernel

noncomputable def aC1861 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1861a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1861 : qC1861.run scC18 [] aC1861 [fC1861a] = true := by decide +kernel

noncomputable def aC1862 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1862a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1862 : qC1862.run scC18 [] aC1862 [fC1862a] = true := by decide +kernel

noncomputable def aC1863 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1863a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1863 : qC1863.run scC18 [] aC1863 [fC1863a] = true := by decide +kernel

noncomputable def aC1864 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1864a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1864 : qC1864.run scC18 [] aC1864 [fC1864a] = true := by decide +kernel

noncomputable def aC1865 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1865a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1865 : qC1865.run scC18 [] aC1865 [fC1865a] = true := by decide +kernel

noncomputable def aC1866 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1866a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1866 : qC1866.run scC18 [] aC1866 [fC1866a] = true := by decide +kernel

noncomputable def aC1867 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1867a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1867 : qC1867.run scC18 [] aC1867 [fC1867a] = true := by decide +kernel

noncomputable def aC1868 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1868a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1868 : qC1868.run scC18 [] aC1868 [fC1868a] = true := by decide +kernel

noncomputable def aC1869 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1869a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1869 : qC1869.run scC18 [] aC1869 [fC1869a] = true := by decide +kernel

noncomputable def aC1870 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1870a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1870 : qC1870.run scC18 [] aC1870 [fC1870a] = true := by decide +kernel

noncomputable def aC1871 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1871a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1871 : qC1871.run scC18 [] aC1871 [fC1871a] = true := by decide +kernel

noncomputable def aC1872 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1872a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1872 : qC1872.run scC18 [] aC1872 [fC1872a] = true := by decide +kernel

noncomputable def aC1873 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1873a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1873 : qC1873.run scC18 [] aC1873 [fC1873a] = true := by decide +kernel

noncomputable def aC1874 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1874a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1874 : qC1874.run scC18 [] aC1874 [fC1874a] = true := by decide +kernel

noncomputable def aC1875 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1875a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1875 : qC1875.run scC18 [] aC1875 [fC1875a] = true := by decide +kernel

noncomputable def aC1876 : Tr := tieT% scC18 1 0 "Amm"
noncomputable def fC1876a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1876 : qC1876.run scC18 [] aC1876 [fC1876a] = true := by decide +kernel

noncomputable def aC1877 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmmmmmBECmCEmDmDAABCDEmBCEmDAAmmmmmmmmmmmmmECCmAABECmBECmAAmmmmmmmmmCDDmACEDmBACEDmBAAmmmmmmmmmmmDAECDBAECDBEAAmCDmmmmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC1877a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC1877b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1877c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1877d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1877e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1877 : qC1877.run scC18 [] aC1877 [fC1877a, fC1877b, fC1877c, fC1877d, fC1877e] = true := by decide +kernel

noncomputable def aC1878 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmAABDCmBDCmAAmmmmmmmmmmCDDmEmEAABCEDmBCDmEAAmmmmmmmmmmmmDEEmACDEmBACDEmBAAmmmmmmmmmmmEADCEBADCEBDAAmCEmmmmAmmmmmmADmmmmmmmBmCmDmmmmmm"
noncomputable def fC1878a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC1878b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1878c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1878d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1878e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1878 : qC1878.run scC18 [] aC1878 [fC1878a, fC1878b, fC1878c, fC1878d, fC1878e] = true := by decide +kernel

noncomputable def aC1879 : Tr := tieT% scC18 5 0 "AmBmBCmCABCABCBAAmmmmmmmmmmmm"
noncomputable def fC1879a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1879b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1879c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1879d : Tr × Tr := (tieT% scC18 5 7 "Amm", tieT% scC18 5 8 "m")
noncomputable def fC1879e : Tr × Tr := (tieT% scC18 5 9 "Amm", tieT% scC18 5 10 "m")
theorem rC1879 : qC1879.run scC18 [] aC1879 [fC1879a, fC1879b, fC1879c, fC1879d, fC1879e] = true := by decide +kernel

noncomputable def aC1880 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1880a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1880b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1880c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1880d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1880e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1880 : qC1880.run scC18 [] aC1880 [fC1880a, fC1880b, fC1880c, fC1880d, fC1880e] = true := by decide +kernel

noncomputable def aC1881 : Tr := tieT% scC18 2 0 "AmBmBABABAAmmmmmmmm"
noncomputable def fC1881a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1881b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1881 : qC1881.run scC18 [] aC1881 [fC1881a, fC1881b] = true := by decide +kernel

noncomputable def aC1882 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCACBABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1882a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC1882b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1882c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC1882 : qC1882.run scC18 [] aC1882 [fC1882a, fC1882b, fC1882c] = true := by decide +kernel

noncomputable def aC1883 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmmmmmBCDmDCmEmEAABDECmBDCmEAAmmmmmmmmmmmmmCDDmAABCDmBCDmAAmmmmmmmmmDEEmADCEmBACEmDBAAmmmmmmmmmmmEACDEBACDEBCAAmDEmmmmAmmmmmmACmmmmmmmBmCmDmmmmmm"
noncomputable def fC1883a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC1883b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1883c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1883d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1883e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1883 : qC1883.run scC18 [] aC1883 [fC1883a, fC1883b, fC1883c, fC1883d, fC1883e] = true := by decide +kernel

noncomputable def aC1884 : Tr := tieT% scC18 5 0 "AmBmBDmDABDABDBAAmmmmmmmmmmmm"
noncomputable def fC1884a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1884b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1884c : Tr × Tr := (tieT% scC18 5 5 "Amm", tieT% scC18 5 6 "m")
noncomputable def fC1884d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1884e : Tr × Tr := (tieT% scC18 5 9 "Amm", tieT% scC18 5 10 "m")
theorem rC1884 : qC1884.run scC18 [] aC1884 [fC1884a, fC1884b, fC1884c, fC1884d, fC1884e] = true := by decide +kernel

noncomputable def aC1885 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1885a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1885b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1885c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1885d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1885e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1885 : qC1885.run scC18 [] aC1885 [fC1885a, fC1885b, fC1885c, fC1885d, fC1885e] = true := by decide +kernel

noncomputable def aC1886 : Tr := tieT% scC18 2 0 "AmBmBABABAAmmmmmmmm"
noncomputable def fC1886a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "m")
noncomputable def fC1886b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1886 : qC1886.run scC18 [] aC1886 [fC1886a, fC1886b] = true := by decide +kernel

noncomputable def aC1887 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1887a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC1887b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1887c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC1887 : qC1887.run scC18 [] aC1887 [fC1887a, fC1887b, fC1887c] = true := by decide +kernel

noncomputable def aC1888 : Tr := tieT% scC18 5 0 "AmBmBEmEABEABEEAAmmmmmmmmmmmm"
noncomputable def fC1888a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1888b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1888c : Tr × Tr := (tieT% scC18 5 5 "Amm", tieT% scC18 5 6 "m")
noncomputable def fC1888d : Tr × Tr := (tieT% scC18 5 7 "Amm", tieT% scC18 5 8 "m")
noncomputable def fC1888e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1888 : qC1888.run scC18 [] aC1888 [fC1888a, fC1888b, fC1888c, fC1888d, fC1888e] = true := by decide +kernel

noncomputable def aC1889 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1889a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1889b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1889c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1889d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1889e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1889 : qC1889.run scC18 [] aC1889 [fC1889a, fC1889b, fC1889c, fC1889d, fC1889e] = true := by decide +kernel

noncomputable def aC1890 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1890a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1890b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1890c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1890d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1890e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1890 : qC1890.run scC18 [] aC1890 [fC1890a, fC1890b, fC1890c, fC1890d, fC1890e] = true := by decide +kernel

noncomputable def aC1891 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEACDEBACDEBCAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1891a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1891b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1891c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1891d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1891e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1891 : qC1891.run scC18 [] aC1891 [fC1891a, fC1891b, fC1891c, fC1891d, fC1891e] = true := by decide +kernel

noncomputable def aC1892 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1892a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1892b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1892c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1892d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1892e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1892 : qC1892.run scC18 [] aC1892 [fC1892a, fC1892b, fC1892c, fC1892d, fC1892e] = true := by decide +kernel

noncomputable def aC1893 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1893a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1893b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1893c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1893d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1893e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1893 : qC1893.run scC18 [] aC1893 [fC1893a, fC1893b, fC1893c, fC1893d, fC1893e] = true := by decide +kernel

noncomputable def aC1894 : Tr := tieT% scC18 2 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmAmmAmmBmBABmmmmm"
noncomputable def fC1894a : Tr × Tr := (tieT% scC18 2 1 "m", tieT% scC18 2 2 "BmBmm")
noncomputable def fC1894b : Tr × Tr := (tieT% scC18 2 3 "m", tieT% scC18 2 4 "m")
theorem rC1894 : qC1894.run scC18 [] aC1894 [fC1894a, fC1894b] = true := by decide +kernel

noncomputable def aC1895 : Tr := tieT% scC18 1 0 "AmAAAAmmmmm"
noncomputable def fC1895a : Tr × Tr := (tieT% scC18 1 1 "m", tieT% scC18 1 2 "m")
theorem rC1895 : qC1895.run scC18 [] aC1895 [fC1895a] = true := by decide +kernel

noncomputable def aC1896 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmBAmmmBmAmmAmmBmBABmmmmm"
noncomputable def fC1896a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC1896b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1896c : Tr × Tr := (tieT% scC18 3 5 "AmBAABmBmBmABmAq0;mmmmBABABABAq0;BAtmAmtmmmttABtBAAmmmmmmABmmmABmmmAAmmmAq1;AmmBmABtBAAmmmmmmABmmmAmmBmABBAAmmmmmBmAmmAmmBmABBAAmmmmmBmBmmm", tieT% scC18 3 6 "m")
theorem rC1896 : qC1896.run scC18 [qC1894, qC1895] aC1896 [fC1896a, fC1896b, fC1896c] = true := by decide +kernel

noncomputable def aC1897 : Tr := tieT% scC18 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1897a : Tr × Tr := (tieT% scC18 3 1 "m", tieT% scC18 3 2 "BmBmm")
noncomputable def fC1897b : Tr × Tr := (tieT% scC18 3 3 "m", tieT% scC18 3 4 "m")
noncomputable def fC1897c : Tr × Tr := (tieT% scC18 3 5 "m", tieT% scC18 3 6 "m")
theorem rC1897 : qC1897.run scC18 [] aC1897 [fC1897a, fC1897b, fC1897c] = true := by decide +kernel

noncomputable def aC1898 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAEDCBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1898a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1898b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1898c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1898d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1898e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1898 : qC1898.run scC18 [] aC1898 [fC1898a, fC1898b, fC1898c, fC1898d, fC1898e] = true := by decide +kernel

noncomputable def aC1899 : Tr := tieT% scC18 5 0 "AmBmBCmCDmDEmEAECDBAEDCBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1899a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "m")
noncomputable def fC1899b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC1899c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC1899d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC1899e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC1899 : qC1899.run scC18 [] aC1899 [fC1899a, fC1899b, fC1899c, fC1899d, fC1899e] = true := by decide +kernel

noncomputable def aC18100 : Tr := tieT% scC18 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmAABECmBECmAAmEmmmmmmmmmmCDEmEDmACEDmBACEDmBAAmEmmmmmmmmmmmmDEEmAABCDEmBCEmDAAmEmCmmmmmmmmmmmEAECDBAECDBEAAmCDmmmmAmmmmmmAEmmmmmmmBmCmEmmmmmm"
noncomputable def fC18100a : Tr × Tr := (tieT% scC18 5 1 "m", tieT% scC18 5 2 "BmBmm")
noncomputable def fC18100b : Tr × Tr := (tieT% scC18 5 3 "m", tieT% scC18 5 4 "m")
noncomputable def fC18100c : Tr × Tr := (tieT% scC18 5 5 "m", tieT% scC18 5 6 "m")
noncomputable def fC18100d : Tr × Tr := (tieT% scC18 5 7 "m", tieT% scC18 5 8 "m")
noncomputable def fC18100e : Tr × Tr := (tieT% scC18 5 9 "m", tieT% scC18 5 10 "m")
theorem rC18100 : qC18100.run scC18 [] aC18100 [fC18100a, fC18100b, fC18100c, fC18100d, fC18100e] = true := by decide +kernel

noncomputable def tC180 : Tr := srch% scC18 nC180 "sttsttttt1zz13mm03m2mzz13mm0mz1m0mtmm1tmm0tm0mmmt1tm31mm2mm0mtm3mm130mtmm21mm1m0mm0t03mm3mm30mm2mm3m2mmttmt1mm13tmm2m1mm0m0mmt1t30mm2m0mm3mtmm0t3m0mm3mmt03mmm3mmt013m2mm3mmt3mmm131mm21mmm02mm3m0mmtttm0mtm2m1mmt02mt10mtm12m0mtm2m1mmmm1tmmmt2m1tm1mm0mtm2m0mmt2mtmmm002mmmmt0t20mm10mmm20mm10mmmtmt2mm2mm0t2tm0mm1m0mm2tmm102mmm0mmt2m1mm2m1mmsttt131mm20mm1mm0tm03mm3mmt3mm2mm131tm3tmtmmm0tm3mmtm31m0m3mm2mm2t1mm1m0mm1tm3m2m1mm03mmtm3m2mm0t30mm2mm300mmm2m0mm3tmtm3mm2m1m0mm1t31m0m31ttmmm0m3m2mm2t0tmmmttt1m0mmmmmtmttmmm21m0mtmttmmm1m0m30tmmm1m2mm31m0mm21m0mm1m0mm0t30mt0tmm3mmttt30mm2mmmmm20mtmttmmm0m110m3mmtmtttmmmmtmtmm03m2mm3m2mmt3t3m2m1mm3tmm2mm2tm2mm11mm0m2mm2t32m1mm3t2mmt2m1mmm1mmm1t3m1mmm0t0mmmmtt1231tmm0tmm3mm1tmm0tmmm1m0m2mm030tmmm2m10mmmtt3m2m1m0m3mm3m2m1mm3m02mmm131tmm0m3m2mm21m0mtmm1m0m3mm0t30mm20mm10mmm03m2mm3m2mm3m2tmm1m0mm1t31tmm0m31mmm21m0m3mm1m0m3mm31m0m31mmm21m0m3mm1m0m3mm0t023mmm3tmm2m1mm03mm33mm2m1mm3ttm3mm3mtmmt2m1m0mm2tmm1m0mmttt01t3m2mm23mmmtm3mm0t3mmmm131m03mmm21mmtm0mm0t3m0mm3m2mm3m2m0mm01t30mt2mmttmmm21m0mtmm1m0mtmtmm31tm3mm0mm21m0mm1m0mmt30mm20mm10mmm03m2mm3mmt3m2m1mm3tmm2m1mmt1t30t13mm3mm1mmt3mm3mm21t3mmm0m3mm1tmm0tmmm31tmmt0m3m2mm0m3mm21mt0m23mmm0mm1m0mt3mmm0t30tmm3mm20mm0mmt103mm32mm2mm0mm230mm0mm1mmt3m2m1m0mm3tm3mm12tm2mmm0mm01t301tmmtmmtm3mm21m0mm13mm0mtm3mm301mm3m2mm20m3mm1m0m3mmt30mm02mm2mm30m0mm20mm10mm0mmt33m0tmmm2tmtmm11m3mm0mm3tmm23mm1m0mtm3mmt0t2t0mm0mm1tmmm2t0tmmm0mmt10mm0mm1mmt2m1mmt2mm02mmmt0t2m1m0mm2m1mmt1mm2mm020mm10mmm2mmtt0t120mt20mmmtt2mmmm0mt2mmtmm0mt2mmtt0mmmm120m2mm0tmmm0mmt2t2mm2m0mm01t2mm1mmt2mm0mmt2mm1mm02t2m1mm2mm1tm21mmmt0mmmtt2mm1mm2mm0t20mtmm10mtmm0mm20mm10mm0mmt2m01mmt1mm2mm2mt01mmt2mmm1m0mmt02t0mm0mm1t0mm0mmt0mmm1t2tmmtmm2mm0tmmtm2mm020mtmm1t0mmmtmmt2m1m0mtmm2m1m0mmsttttmt1t3mm30mm2mm0mtm2mm131mm0tmmm03mtmtmmtm1mmtt130mm2mm03mm1mm0130mm20mmm1mm03mmm013t0t1mmmm1mt0mm0mm2t0tmmmt0mm0mm1ttmmmt0mmt0mmmt03mm3mmt230mmm0mm3m2mmt13mmm1mmt01t30t13mmm13mm3mmtm3mm201tm3mmtmmtmmt01mmm01mmm23t1m0m3tmm2mm01mmt3m2mmm1tmm0tmmt3mmt2mmm1tmm0tmmt0mmt3mmmt03mtm2mm3m2mm30mtmt0mmm20mtmtmm0tmmtmtmmtt13tmm2mmm3m1mm3tm2mm2tmtmm0tm1mmtmm01t30t13mmmmt2mm31mm2mm20t1mmmtmmt1m0m3mm1m0m0mm3t0m3mm01mmmt20m3mm1m0mm201mmm0mmt0t3m2mm2mm1t3m2mm3m2mmmt30mm20mm0m1mm3m2mmt3t3m2mmm2t2mmm0t10mmm1mmtmmt133mm23mmm0m3mm123t1mm1mmmm0mmtt01t301tmmmtmm201mmm0tmmm301mmt3mmm201mmtmm0mmt30mm20mm0mm30mm02mm2m1mmt13t3m0mmtt1mmmm2t2mmtmmtmtmm0tmmt1mmm13m2mm0mt1mm1mm01t30mm21m0mm0mm30mm20mm0mmt30mm120mmmm30mm2m0mmt23tmmm01mmm3m2m01mmmt0130tmmm20tmmmt0mm0mmt3m2mm03mm13mmmt3m2m01mmtmm13mm0m1mm01301mmm2t0mm0mmt0mm0mm0tmm3mtmmt3m1m0mm3m2m0mmttttm1t3tm13mmm2tm1m0mmm3t1tt2mmmm0tmmmt1m0m3mm1mmt21tmm0m2tm1mmm1tmmmt21m0mt231mm1m0mmm2mm1m0mm2m1mmt0mm0t3mmt3m0mm0m1mmt3m1mm3t2mm1mm2m13mm0mtm3m02mmmtt1tt23mmm3mm3mm0t0mmm3tt1m0mmmm2tt31m0mmmmm1tt0m233mmmmmm0tt0m3m2mmmmt3ttm2mm1m0mtmm2tm31m0mmm1t3mm1ttmmm0tmm3tmt1mmm2mtmtmm0tm30mtmtmm0mtmt23mmmmttm2mmt3m1m0mm31tm3mmtm0mm122mm30mmtm1m0mm03mm3mtm1m0mmt3m2m1m0m3t3m1m0mt3m1m0mmttt1m0mmmmmm2t3t2m1m0mmttt1m0m31mmmmmm2m1m0mmm1t31m0mt31mm2m1mmttt31m0m3mm2m1mmmmm21m0mtmttmmm1m0mttm21mmmttt31mm2mmmmmm0t0mt133mm232mm2m1mmmmttt33m12mmm232mm2mmm3mmmmmsmtt0mtq0;mmmmtt1m0mmmmt13mm0mt2mmm12mm0mm13tm1mm2tm1mmtmm0tm3mmtm3mmt1tt31m0mm21mm1mm313mm03mm3mm201mmm013mmmm31tmm0mt3mmt3m2mmm2t1m0mmt0mm1mm1m0mtmtmmt03tmm2tmm0mmt3mm3m1mm030mtmm2tmtmmtmt0mmm13t3mmm2tmmmtmm01t31tmm0tmmtmm21m0mmt1m0mm1mm3t1m0mm1mm21mt0mmmt1mm1mmt3tmm0tmm2mmt3m12mmm3m2mmtt23mm1mm3m2m1mmt3m2m0mm3m2mmtt1t31tmm0m3mm201mmm1m0mm3t1m0mm1mm21m0mmt0mm1mm0t30mm2m0mm013mmm23mmmt3m2m1mm3m2m1mm1t31m0mm21m0mm1mm31m0mm21m0mm0mm0t3m0m1mm01mm3m2mmt3m2m1mm3m2m1m0mmt123t1mm1mmt1mm1mmt1mm1mm0t3m2mm3m2mmt3m2m1m0mm3m2m0mm131mtmm2t0mm1mmt1mm1mm0t2mm3m2mmt3m1m0mm3m2m1mmttt0t2mmmmt02mtmmm002m1mmt2mm2mmt2mmmt0t2m1mm12tmmtmmmt2mmt0mm2mm0t2tmm1tmmtmm2m1mmtt2mmm2mmtt0t2m1mm2m1mmtm0mm0t2mm2mmtmmt02m1mmtmm02mmmtttttmtmmtt1mmmtm1mmtt1t01mmmt011mm01tmtmmmmmm0tmt10mmmmm0mmt01tm1mmmm1ttmm1mm0tmmmtt1ttmmm0ttmmtmmt0mmtmm1tmm0mmt1m0mm1m0mmttt1m0mm1mm1m0mmt1mm1mm"
theorem cC180 : scC18.run [] [qC180] tC180 nC180 = true := by decide +kernel

noncomputable def tC181 : Tr := srch% scC18 nC181 "stttt0ttmmmm0mm0t0t2mm122mmtmtmt2mmmm2mmt022mmm2m1tm21mmmm012mmm2m1tmmmtmtt2m0mm2m10tm2mmm0mm21t2mmmt0mm0mt2m0mmtt2m0mmmm1t021mtmm1mm2mtm21mm1mm1m2tmttmmm0mt1m20mm0mtm2mmmt002m1mm2m1mm02mmm020mt0m2m1mmtt1mmmm10m2t1m0mmtt1m0mmmmtmtt0mmmm0mt2mmtt2m0mmmm2t1mm2tm2tmm1mm01mtm2m1m0mmm0121tmt2m1mmmtm021mtm0tmmtm1m2mmmtm0tm212mmm1m2mmmt0mm1t20mm1tm2m1mm0mm21m0mt2m1mmm1m0tmmt20mm12mm0mm21mtmm1m0mt20mm1m0mm1m2m0mt20mm1m0mm2m1m0mt1mmm0t2mm0tmm21tm2m10tmmmmm1tm210mtm2mmmmmt2mm212mm0tm21mmmm1tm21mm1tm2m1tm2m12m1mmmmm021mmmmt2mm02tm20tmmm10tmmtm21mmm0tmmm121mtm0mmmtm20mmm2m1tm0tm212mmm1mmmmtm2mmtt00t121mmm1mm2mm2tm2tm0mmm1tmmtmmt2m0mst0mm0mtmmt0mt0tt3mmtt0mt3mmmmmmt3tm3m2m0mm2tm32m1mmm01tm30mm1m2mmtm0m3mmtm3m1mm3tt3m2m0m3mmmm2tt32m0mmmmm1tt30m3mm21m0mm0mmmm0tt3m0m123mmmmmmt3t3m2mm23mm1m0mtm3m2m0mm12tm32m1m0tmttmmmmmt3m2mm31m0mtm30mm1m2mm12mm02mm2mtm30mm1m2mm0tm3m20mtm2m3mmmt3m1mm3tm3m1mm12mtm31mm1m2mm0mtm3m1mm3tt2m1m0m3m2m1m0mt3mmmmm2tt32m0m32m1m0mtmtmmm0mmmm0tt10m331m0mm21m0mtmtmm1m0mm22m31m0mtmtmmm3m21m0mtmtmmm30m0m3tmtmm12mtmtmmm20m310mmm2m1mm10m10m3tmtmm2mtmtmm3mmmmmsmtt0mtq0;mmmmtt0mt2mt0m3mmmmmmmm2tm2mm01mmm0t02m1mm2t20mmmm1tmmm022mm1mm12mmm2tt2mmm2mm0t1mm1mmt1mmtmm0t02tm2mm1tmmm2t2mm2mm1tmmtmm20tmmt2mm2mm01mm1tmmmtt121mmm0mm22mm01mmm02t2m1mm2m0mm1tm0mmtm0mmtmmtt0t120mtmm0mm0mm20mm10mmmt2t2mmm01tmmtmm2mtm0mmt2m01mmtt1mmmm12mm0mm0t20mm10mm0mm20mm10mmmt12mm0mtmm12mm0mttmmm0t2t0mmm1t0mmmtmm20mm10mmmt2tmm0t1mmmtmm1t2mmm0mtmmtstttmt01tm23mmmmm013t01m3mmm0mm20t1mmmtm321mmm21m0mm1mm0t1mmmtmm0t3mmmtm3mmt3m0mm3m2m1mmt0tt1t30mm20mm0mm2mm3m0mm13mmm13mmmt3t2m1mmttt2mmmmm02tmtttmmmm1t1m3m2mmttt3mmmmmt3mmtt3mtmmmmt3m0tm2mmm3tt3mm1mmt2m1mmm02t3tmmmt31mmmm1t31mmtm1mmt3m21mmmmttm3mmt30m0mm2mmmtt3mm3m02mmm3t3m2m1mmt3m2m1m0m3m2mm3m2m0m2m1m0mtmm2t32mmm32mt1m0mm0m32m1mmm2m1mm1t30mm1mmt31m0m3m2mm1m0m2m3m2mm0m31m0tmm23tmmmtmm22m0mm1m30mtmm2m0mtmmt0m3m0mm030mtm3m2mm20mtm3mm10mtm3m2mmmt30mm02m13m0mmmtm3m0mm3023tm3m2m1mmm1tm31mm2m1mmmtm3m2m1mm232m0mm2mm101t3m2mm331mm2m1mm2m31mm2m1mm3m2mmt3m2mm2331mm2m1mmm31mm2m1mm03m2mm3tm3m2m1mm02m1tm31mm2m1mmmtm3m2m1mmtt3m0m0m3m2m0mtsmtt0mtq1;mmmmtt3mtsmtt0mtq2;mmmmt2m1m0m3mmmmm3m2m1mm3mt0mmm01t3mm23mmmtmmtmmt1t31m0tmmm2t0mm0mmtm0mm3t01mm3mm1m0m3mm20t1mmmtmm1tmm0mtm2mm0t3m2mm30mm2tmmtm0mmt3mtm2mm13tm3mm2mm0mm0t1t3t1m0m2mm0mm2t1m0mm0mm1m0mm301mmm20mm0mmtt30mm0m2mm0mm03mm3mm130t1mmmm20tmmm0tmmm30mm20mm1mmt3tmm012tmmmmm0tt23mmm3mm3m2mmmttttm1mmt1m0m3mm131mtm0mm2t1mm1m0m32tm0mmm21mmm1m0mm0tm3mmt2m1mm3m2m1m0m3mmt1tt31mmt21mmmm2mm3mmt0t3mmm3t0tmmmttt2m1m0mm3mmmmt2t32mm2mm32m0mm2m1m0mtm3mm011m3m0mm3mm3m2m1m0mtm3mm2tt3t2m1m0mtmm2mm2mt1m0m3t2mmm2mmt1mmmmm1ttt1m3m20mmm3mmmm0tt3mmmm3t2m0mmt3m2m1m0m3mmm2ttm32m1mm0tmmmt32m1m0mm2m1m0m3tmtmmmm1t1m3m0mmt31m0m3mm1m0m2m3mmm0t3mmt3m20m3mmmmt3m2m1m0mtm3mm3t2m1mm3tmm2m1tmm0mtm2m1mm2tmtm32m1m0mm2mm1t1m3m2mm31tmm0mtm1m3m2mm21m0tmmm1tmm0mtm1m3m2mm0tm30mtm3mm20mtm0m32mmmmt3m1m0mm23t3m2mm3m2m1m0mtm3mmtm32m1m0mmm01t3m2mm31m0mtm3mm12mm0m2mtm3mmtm3m20mtm3mmmt3m2m1mm3tm2m1mm2m1tm1m3m2mm0tm3mmt3mm3m2m1m0mtm3mm0mt3m2m1mt0m3msttt0mq3;mmmmmt0m2m1mm0mmt0mm3m2mm13tmm12mmtmm03mmtt3mm2mm2mmt1tt230mmtmm0mm231m0mm1mm1mm3t1m0mm1m0m3mm21tmmt0mm0mm1tmm0tmmtmmt0t2mm3mm2mm03tm0mm0tmmtmmt3m2mm3m2mm0t1t2t31m0m2mm0mm3mmt1m0mmm230mm1mmmtt30mm2mm3mm0mm131m0mm21m0mm0tmmm3m2mmt13tmm2tmmm0mm3m2ttmmmt1mm1mmttttt0t2ttmmm0mtt1mmmm1mmtq4;2m1mm0mmm0mmt0t2mm2mmt2mmm02m1mmmtt02mtmm2mm0t2mm2mm2mm0tt12mmm2mm2mmt2mm2mmtt0t20mm10mm0mm20mm1mmt2m1m0mmt2m1m0mm2m1mm0t20mm10mm0mm2m1mmt1mm2m0mmt02tmmt1mm1mm2m0tmmm012tmm0mmm2m1m0mmttttmtt1tmtmmm0mm1mmtt1mm1mm0t1mmt1tt1mmmmm1mmtmmttt01mmm01mtmmm01mmmt1m0mmt1mm0mmttt1mm1mm1mmttmm1mm"
theorem cC181 : scC18.run [] [qC181, qC182, qC183, qC184, qC185] tC181 nC181 = true := by decide +kernel

noncomputable def tC182 : Tr := srch% scC18 nC182 "rrtttmtt21mmm2102mmm0mtm2m1mm1m02mm2t1mm12tm0mmm0m2mtm1mmtm1m02mm20tm12mmmtmtm2m1mmtm1m0m1m0m2mmrttmmmmmttt21m0mmt1mm1mm2mm21m0mtm1mm1mm21tttmmm2mmt0tmm21mmm0tmmmt1m0mmt1m0mt2mmm1m0mmtt2t1201mmtmmt1mm1mm0tm2m0mm1mm1t21m0m2mm1m0mmm0t12m0mmmm21tm2mmt0mm0m1mmt1m0mm1mmt1m02mmtm21mmm0t1mmm2tmmm2t012mmm20tt1m2mmmmt21mmm21tmmtm0m2mmtm1mm0tmmmtt1mttt0m21m0m21m0m2mm1m0mm1m0mm0mm0mm0mm1m0mm12mm0mm1tm2mm0tmmttmmttmmmt21t21mmm21mmm0t2mm2mmt2mm21mmm1t2mmm0tmmtm2mm2t12mm0m20mmtmm012mmm2mm1tmm0tmmt2mm2mmtttmmtt2mm12mm2m0mmt21tmm0tmm2m1mm0t1mmm2tm0tmmm0t1mmtmm2mtm1mmt21m0m2mm1m0mt21m0mm0mmm21m0m1mm01mmmtt2t121mmm0mm1t2mmm0mm1t2mmtmm0tmmtmm2t01mm2mm1mtt0mtt2mmmmm0mm01tmmmtmtmmt20t1mm1mm2mm1tmm0tmmtmm2t012mmm2m1mm1m0m2mm1tmmt0m2mm0mmttttmmt1m0mm10ttmm1m0mmtmmtm0mmttt101mm0m1tmmm001mtm0tm1m1tm001tm1m0tmtmmm1tmtmt0mmmmmm0mtm1m0mmmmm10mm0mm10mm0mmt10mm01m0mmm10tm1mmm0mmttt101tmmtmmtmm0tmmm10t1mmmtmmtmm10tmmtmm0tmtmmmt10tm1mmm0mm10mmmtttmtt10mm0mm1m0t1mmmt1mm1m0tmmmttt10mm0m1m0mm10mm0m1mm10mtmm0mm10mmmtt1tmmm10t1mmmtmm0mmt10mtm1mm0tmmm10tmm1mm0t1m0mm1m0mm1mmttt10tt1mmmmt1m0mm1m0tmtmmm0tt10mmmm1mm1t0mm0tmttmmmt1m0mm1mmt0tmmm0t10mmmtmmt0m1mm10mtmm0m1m0mm1010mtmmtm0mtmm1tmtmm0mtmm0t1mm1mm10mt1mmttt1mmmmm0mt1t0t1mmtmmmt0mm0mmt0tmttmmm01mm1mtmm0mtt1mmmmtttttt10mm0mmmmmmmm1t010mm0mt1m0mmm10mm0tmmm0m10mmtmmt01t0m1mm0mmtmm10tt1mm10mmm1mmtmmt0mm01mmm0mt0mtmmmt10tmmt10m1tmmtmmtmmmt0mm0mm10tmmt1mm1m0mm0mtm1mmtttmtmtm0m0mmtt00tmtmmtmtmt0m0mtmmmt00mm0mmrt0mm0mtm1m0tm1m0m1m0mmmmm0t0mtmmm0ttmmt0mm0m0mt0mttmmmmtt0tt00mtt00mt0mr0mmmmm0tr0mmmmmr0mmmmmmr0mtm0mmmmmm0tr0mtm0mtm0mmmmm0ttmtm00t0tr0mtm0mmmmr0mtm0mmmmmt0r0mtm0mtm0mmmmr0mtm0mtm0mmmmmmmtt0mmmmm0mtm0m0mttm0mtm0mtm0mr0mt00m0mttm0mmmtm00mmm0mrtmmmmmmt0mt0mt0mr0mt0t0m0mtm0mmmtm0tm0m0mmm0mrtmmmmmmr0mt00m0mttmtmmmtm00mtm0mmm0mrtmmmmmmr0mt0t0m0mtmtmmmtm00mtm0mmm0mrtmmmmmm0tm0m0mtr0m0mrtmmmmmmr0m0mrtmmmmmmr0mt0t0m0mtmt0mmmmt0tmmm00mtm0mtmt0mmmtm0tm00mmmmt0mrtmmmmmmmt00tmtm0tm00mmmmmt0mr0mt0t0mt0mtm1m0mmmmt0tm0tm1m0mm1mmm0t0mtm10mm0mtmttmmmmttm01tm010mmmm01m0mmmm01t0t10tt1mmmmtmm0tmmt10mmm10t1mrmmmmm0tmmt1mmmtt10mm0m1m0mmmmt1m0tmmmmt0mmm0tt10mtm10mtm1rmmmmm0tmmmtt10m10m1mrmmmm0m1m0mmmmmtt10tm10tmmm0mtmmtmm0tm1mmm10t1m0t1mmmmmm01ttm01rmmmmm0mm0tmmtm1mtmmtmmt1m0mt1m0tm1mrmmmm10mm0mt1mrmmm1rmmmrmmmmt1m0tmmm1m0tm1m0t10tmmm0t1rmmmrmmmmtm1mrmmmt1m0mmmmmtt0m0m0mmmmmmr0mt0mt0t0t1m1m0mmm1m1mtmmt1m0m10mm0mtmttmmmmtm10tm1mt01m0mmmmm0t1tm010mmmm01m0mmm10t10tt1mmmmt1m0tmmmm0tmmt10mtmmm10t1mrmmmmm0tmmt1mmmmt1m0t1m0mmmmm0t10mtm10mtm1rmmmmm0tmmmmt10tm10tmmm0mtmm1mm0tm1mmm10t1m0t1mrmmmmmmm01t0tm1rmmmmt1mmm0mm0tmmtmmtmmtm1m0tmmm0m1t0tt1mmmmtm10mtm0mmmttt0m10m1mmmmmmt0tt0m1m1m0mt1m0tm1mrmmmmt10mm0m1mrmmmmmmt01mtm1m0t10tmmm0t1rmmmrmmmmtm1mrmmmt1m0mmmmmmttt0mmmmmmmmrtt0m0m1t0m1mtmmmt0m1t01m0mmm0tt1mmmmmt010t10tt1mmmmt1m0tmmmm0tmmt1tm01rmmmmmm0mmmt1m0t1mtmmmmm0t10tmmtm1tm0m1mrmmmm0ttmmmtm1m0mmmt10tm1m0tm1mmmtmm0tm1mmm1m01t0t1rmmmrmmmmmm0ttmmmttmmt1mrmmmmtm1m0tm1mrmmmm1mt0mmm0tt1m0m1m0m10mtmm0mt1mrmmm1rmmmrmmmmm1m01t0tmmmmt0t1m0tm1mrmmmm10t1mrmmmmm0t1rmmmrmmmmt1mrmmm1mrmmmm0mmmt0m10m10m1mtmttmmm0mtmtmm0mmmmmmmtt0mttt0mrmmmmmm0mm00mm0mmtt0t0tmmtmm0mmt0tmmmm0mmt0tmmm0tmmm"
theorem cC182 : scC18.run [] [] tC182 nC182 = true := by decide +kernel

end AK
