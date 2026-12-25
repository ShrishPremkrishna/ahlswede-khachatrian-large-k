import Cert.TC170

/-! # The search tree of box C17, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC170 : Tr := tieT% scC17 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC170a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC170b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC170c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC170d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC170e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC170 : qC170.run scC17 [] aC170 [fC170a, fC170b, fC170c, fC170d, fC170e] = true := by decide +kernel

noncomputable def aC171 : Tr := tieT% scC17 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC171a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC171b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC171c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC171d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC171e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC171 : qC171.run scC17 [] aC171 [fC171a, fC171b, fC171c, fC171d, fC171e] = true := by decide +kernel

noncomputable def aC172 : Tr := tieT% scC17 5 0 "AmEmEBmBCmCDmDAECDBAECDBEAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC172a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC172b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC172c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC172d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC172e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC172 : qC172.run scC17 [] aC172 [fC172a, fC172b, fC172c, fC172d, fC172e] = true := by decide +kernel

noncomputable def aC173 : Tr := tieT% scC17 5 0 "AmBmBCmCEmEDmDAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC173a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC173b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC173c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC173d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC173e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC173 : qC173.run scC17 [] aC173 [fC173a, fC173b, fC173c, fC173d, fC173e] = true := by decide +kernel

noncomputable def aC174 : Tr := tieT% scC17 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC174a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC174b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC174c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC174d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC174e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC174 : qC174.run scC17 [] aC174 [fC174a, fC174b, fC174c, fC174d, fC174e] = true := by decide +kernel

noncomputable def aC175 : Tr := tieT% scC17 5 0 "AmBmBCmCDmDEmEADECBADECBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC175a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC175b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC175c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC175d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC175e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC175 : qC175.run scC17 [] aC175 [fC175a, fC175b, fC175c, fC175d, fC175e] = true := by decide +kernel

noncomputable def aC176 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC176a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC176b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC176 : qC176.run scC17 [] aC176 [fC176a, fC176b] = true := by decide +kernel

noncomputable def aC177 : Tr := tieT% scC17 3 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC177a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "m")
noncomputable def fC177b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC177c : Tr × Tr := (tieT% scC17 3 5 "AmBmBABABABAq0;Bmtmmmmmmmmm", tieT% scC17 3 6 "m")
theorem rC177 : qC177.run scC17 [qC176] aC177 [fC177a, fC177b, fC177c] = true := by decide +kernel

noncomputable def aC178 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC178a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC178b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC178c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC178 : qC178.run scC17 [] aC178 [fC178a, fC178b, fC178c] = true := by decide +kernel

noncomputable def aC179 : Tr := tieT% scC17 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC179a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC179b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC179c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC179d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC179e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC179 : qC179.run scC17 [] aC179 [fC179a, fC179b, fC179c, fC179d, fC179e] = true := by decide +kernel

noncomputable def aC1710 : Tr := tieT% scC17 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC1710a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC1710b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC1710c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC1710d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC1710e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC1710 : qC1710.run scC17 [] aC1710 [fC1710a, fC1710b, fC1710c, fC1710d, fC1710e] = true := by decide +kernel

noncomputable def aC1711 : Tr := tieT% scC17 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmmmmmmmmmmmmmmmmmm"
noncomputable def fC1711a : Tr × Tr := (tieT% scC17 5 1 "m", tieT% scC17 5 2 "m")
noncomputable def fC1711b : Tr × Tr := (tieT% scC17 5 3 "m", tieT% scC17 5 4 "m")
noncomputable def fC1711c : Tr × Tr := (tieT% scC17 5 5 "m", tieT% scC17 5 6 "m")
noncomputable def fC1711d : Tr × Tr := (tieT% scC17 5 7 "m", tieT% scC17 5 8 "m")
noncomputable def fC1711e : Tr × Tr := (tieT% scC17 5 9 "m", tieT% scC17 5 10 "m")
theorem rC1711 : qC1711.run scC17 [] aC1711 [fC1711a, fC1711b, fC1711c, fC1711d, fC1711e] = true := by decide +kernel

noncomputable def aC1712 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1712a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1712b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1712 : qC1712.run scC17 [] aC1712 [fC1712a, fC1712b] = true := by decide +kernel

noncomputable def aC1713 : Tr := tieT% scC17 3 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1713a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "m")
noncomputable def fC1713b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1713c : Tr × Tr := (tieT% scC17 3 5 "AmBmBABABABAq0;Bmtmmmmmmmmm", tieT% scC17 3 6 "m")
theorem rC1713 : qC1713.run scC17 [qC1712] aC1713 [fC1713a, fC1713b, fC1713c] = true := by decide +kernel

noncomputable def aC1714 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmCAmmmCBAmmmmBmAmmAmmAmmBmCmBAAmmmmmm"
noncomputable def fC1714a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1714b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1714c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1714 : qC1714.run scC17 [] aC1714 [fC1714a, fC1714b, fC1714c] = true := by decide +kernel

noncomputable def aC1715 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC1715a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "CmCmm")
noncomputable def fC1715b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1715c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1715 : qC1715.run scC17 [] aC1715 [fC1715a, fC1715b, fC1715c] = true := by decide +kernel

noncomputable def aC1716 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC1716a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1716b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1716c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1716 : qC1716.run scC17 [] aC1716 [fC1716a, fC1716b, fC1716c] = true := by decide +kernel

noncomputable def aC1717 : Tr := tieT% scC17 2 0 "AmBmBABABAAmmmmmmmm"
noncomputable def fC1717a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1717b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1717 : qC1717.run scC17 [] aC1717 [fC1717a, fC1717b] = true := by decide +kernel

noncomputable def aC1718 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1718a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1718b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1718 : qC1718.run scC17 [] aC1718 [fC1718a, fC1718b] = true := by decide +kernel

noncomputable def aC1719 : Tr := tieT% scC17 2 0 "Amm"
noncomputable def fC1719a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1719b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1719 : qC1719.run scC17 [] aC1719 [fC1719a, fC1719b] = true := by decide +kernel

noncomputable def aC1720 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1720a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1720 : qC1720.run scC17 [] aC1720 [fC1720a] = true := by decide +kernel

noncomputable def aC1721 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1721a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1721 : qC1721.run scC17 [] aC1721 [fC1721a] = true := by decide +kernel

noncomputable def aC1722 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1722a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1722 : qC1722.run scC17 [] aC1722 [fC1722a] = true := by decide +kernel

noncomputable def aC1723 : Tr := tieT% scC17 1 0 "AmAAsAAmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAmmm0mttA0q1;m0mq2;Am0mmAmmAm0mmAmmmmmAAmmmmm"
noncomputable def fC1723a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1723 : qC1723.run scC17 [qC1720, qC1721, qC1722] aC1723 [fC1723a] = true := by decide +kernel

noncomputable def aC1724 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1724a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1724 : qC1724.run scC17 [] aC1724 [fC1724a] = true := by decide +kernel

noncomputable def aC1725 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1725a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1725 : qC1725.run scC17 [] aC1725 [fC1725a] = true := by decide +kernel

noncomputable def aC1726 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1726a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1726 : qC1726.run scC17 [] aC1726 [fC1726a] = true := by decide +kernel

noncomputable def aC1727 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1727a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1727 : qC1727.run scC17 [] aC1727 [fC1727a] = true := by decide +kernel

noncomputable def aC1728 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1728a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1728 : qC1728.run scC17 [] aC1728 [fC1728a] = true := by decide +kernel

noncomputable def aC1729 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1729a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1729 : qC1729.run scC17 [] aC1729 [fC1729a] = true := by decide +kernel

noncomputable def aC1730 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1730a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1730 : qC1730.run scC17 [] aC1730 [fC1730a] = true := by decide +kernel

noncomputable def aC1731 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1731a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1731 : qC1731.run scC17 [] aC1731 [fC1731a] = true := by decide +kernel

noncomputable def aC1732 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1732a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1732 : qC1732.run scC17 [] aC1732 [fC1732a] = true := by decide +kernel

noncomputable def aC1733 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1733a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1733 : qC1733.run scC17 [] aC1733 [fC1733a] = true := by decide +kernel

noncomputable def aC1734 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1734a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1734 : qC1734.run scC17 [] aC1734 [fC1734a] = true := by decide +kernel

noncomputable def aC1735 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1735a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1735 : qC1735.run scC17 [] aC1735 [fC1735a] = true := by decide +kernel

noncomputable def aC1736 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1736a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1736 : qC1736.run scC17 [] aC1736 [fC1736a] = true := by decide +kernel

noncomputable def aC1737 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1737a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1737 : qC1737.run scC17 [] aC1737 [fC1737a] = true := by decide +kernel

noncomputable def aC1738 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1738a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1738 : qC1738.run scC17 [] aC1738 [fC1738a] = true := by decide +kernel

noncomputable def aC1739 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1739a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1739 : qC1739.run scC17 [] aC1739 [fC1739a] = true := by decide +kernel

noncomputable def aC1740 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1740a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1740 : qC1740.run scC17 [] aC1740 [fC1740a] = true := by decide +kernel

noncomputable def aC1741 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1741a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1741 : qC1741.run scC17 [] aC1741 [fC1741a] = true := by decide +kernel

noncomputable def aC1742 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1742a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1742 : qC1742.run scC17 [] aC1742 [fC1742a] = true := by decide +kernel

noncomputable def aC1743 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1743a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1743 : qC1743.run scC17 [] aC1743 [fC1743a] = true := by decide +kernel

noncomputable def aC1744 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1744a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1744 : qC1744.run scC17 [] aC1744 [fC1744a] = true := by decide +kernel

noncomputable def aC1745 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1745a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1745 : qC1745.run scC17 [] aC1745 [fC1745a] = true := by decide +kernel

noncomputable def aC1746 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1746a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1746 : qC1746.run scC17 [] aC1746 [fC1746a] = true := by decide +kernel

noncomputable def aC1747 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1747a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1747 : qC1747.run scC17 [] aC1747 [fC1747a] = true := by decide +kernel

noncomputable def aC1748 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1748a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1748 : qC1748.run scC17 [] aC1748 [fC1748a] = true := by decide +kernel

noncomputable def aC1749 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1749a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1749 : qC1749.run scC17 [] aC1749 [fC1749a] = true := by decide +kernel

noncomputable def aC1750 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1750a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1750 : qC1750.run scC17 [] aC1750 [fC1750a] = true := by decide +kernel

noncomputable def aC1751 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1751a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1751 : qC1751.run scC17 [] aC1751 [fC1751a] = true := by decide +kernel

noncomputable def aC1752 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1752a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1752 : qC1752.run scC17 [] aC1752 [fC1752a] = true := by decide +kernel

noncomputable def aC1753 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1753a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1753 : qC1753.run scC17 [] aC1753 [fC1753a] = true := by decide +kernel

noncomputable def aC1754 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1754a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1754 : qC1754.run scC17 [] aC1754 [fC1754a] = true := by decide +kernel

noncomputable def aC1755 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1755a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1755 : qC1755.run scC17 [] aC1755 [fC1755a] = true := by decide +kernel

noncomputable def aC1756 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1756a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1756 : qC1756.run scC17 [] aC1756 [fC1756a] = true := by decide +kernel

noncomputable def aC1757 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1757a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1757 : qC1757.run scC17 [] aC1757 [fC1757a] = true := by decide +kernel

noncomputable def aC1758 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1758a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1758 : qC1758.run scC17 [] aC1758 [fC1758a] = true := by decide +kernel

noncomputable def aC1759 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1759a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1759 : qC1759.run scC17 [] aC1759 [fC1759a] = true := by decide +kernel

noncomputable def aC1760 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1760a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1760 : qC1760.run scC17 [] aC1760 [fC1760a] = true := by decide +kernel

noncomputable def aC1761 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1761a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1761 : qC1761.run scC17 [] aC1761 [fC1761a] = true := by decide +kernel

noncomputable def aC1762 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1762a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1762 : qC1762.run scC17 [] aC1762 [fC1762a] = true := by decide +kernel

noncomputable def aC1763 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1763a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1763 : qC1763.run scC17 [] aC1763 [fC1763a] = true := by decide +kernel

noncomputable def aC1764 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1764a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1764 : qC1764.run scC17 [] aC1764 [fC1764a] = true := by decide +kernel

noncomputable def aC1765 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1765a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1765 : qC1765.run scC17 [] aC1765 [fC1765a] = true := by decide +kernel

noncomputable def aC1766 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1766a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1766 : qC1766.run scC17 [] aC1766 [fC1766a] = true := by decide +kernel

noncomputable def aC1767 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1767a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1767 : qC1767.run scC17 [] aC1767 [fC1767a] = true := by decide +kernel

noncomputable def aC1768 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1768a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1768 : qC1768.run scC17 [] aC1768 [fC1768a] = true := by decide +kernel

noncomputable def aC1769 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1769a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1769 : qC1769.run scC17 [] aC1769 [fC1769a] = true := by decide +kernel

noncomputable def aC1770 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1770a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1770 : qC1770.run scC17 [] aC1770 [fC1770a] = true := by decide +kernel

noncomputable def aC1771 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1771a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1771 : qC1771.run scC17 [] aC1771 [fC1771a] = true := by decide +kernel

noncomputable def aC1772 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1772a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1772 : qC1772.run scC17 [] aC1772 [fC1772a] = true := by decide +kernel

noncomputable def aC1773 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1773a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1773 : qC1773.run scC17 [] aC1773 [fC1773a] = true := by decide +kernel

noncomputable def aC1774 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1774a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1774 : qC1774.run scC17 [] aC1774 [fC1774a] = true := by decide +kernel

noncomputable def aC1775 : Tr := tieT% scC17 1 0 "Amm"
noncomputable def fC1775a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1775 : qC1775.run scC17 [] aC1775 [fC1775a] = true := by decide +kernel

noncomputable def aC1776 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC1776a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1776b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1776c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1776 : qC1776.run scC17 [] aC1776 [fC1776a, fC1776b, fC1776c] = true := by decide +kernel

noncomputable def aC1777 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmmmBmAmmmmBmCmBAAmmmmmm"
noncomputable def fC1777a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1777b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1777c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1777 : qC1777.run scC17 [] aC1777 [fC1777a, fC1777b, fC1777c] = true := by decide +kernel

noncomputable def aC1778 : Tr := tieT% scC17 2 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmmBmAmmmBmBABmmmmm"
noncomputable def fC1778a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "BmBmm")
noncomputable def fC1778b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1778 : qC1778.run scC17 [] aC1778 [fC1778a, fC1778b] = true := by decide +kernel

noncomputable def aC1779 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmmBmAmmmBmBABmmmmm"
noncomputable def fC1779a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1779b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1779c : Tr × Tr := (tieT% scC17 3 5 "AmBAABmBmBmABmAq0;mmmmBABABABAq0;BAtmAmtmmmttABttBAAmmmmmmmABmmmABmmmAmmAmAmmBmABttBAAmmmmmmmABmmmmBmABBAAmmmmmBmAmmmBmABBAAmmmmmBmAmmm", tieT% scC17 3 6 "m")
theorem rC1779 : qC1779.run scC17 [qC1778] aC1779 [fC1779a, fC1779b, fC1779c] = true := by decide +kernel

noncomputable def aC1780 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmmmCmAmmmmBmCmBAAmmmmmm"
noncomputable def fC1780a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1780b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1780c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1780 : qC1780.run scC17 [] aC1780 [fC1780a, fC1780b, fC1780c] = true := by decide +kernel

noncomputable def aC1781 : Tr := tieT% scC17 2 0 "Amm"
noncomputable def fC1781a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1781b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1781 : qC1781.run scC17 [] aC1781 [fC1781a, fC1781b] = true := by decide +kernel

noncomputable def aC1782 : Tr := tieT% scC17 2 0 "Amm"
noncomputable def fC1782a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1782b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1782 : qC1782.run scC17 [] aC1782 [fC1782a, fC1782b] = true := by decide +kernel

noncomputable def aC1783 : Tr := tieT% scC17 2 0 "Amm"
noncomputable def fC1783a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1783b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1783 : qC1783.run scC17 [] aC1783 [fC1783a, fC1783b] = true := by decide +kernel

noncomputable def aC1784 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1784a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1784b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1784 : qC1784.run scC17 [] aC1784 [fC1784a, fC1784b] = true := by decide +kernel

noncomputable def aC1785 : Tr := tieT% scC17 1 0 "AmAAAAmAmmmmm"
noncomputable def fC1785a : Tr × Tr := (tieT% scC17 1 1 "m", tieT% scC17 1 2 "m")
theorem rC1785 : qC1785.run scC17 [] aC1785 [fC1785a] = true := by decide +kernel

noncomputable def aC1786 : Tr := tieT% scC17 2 0 "AmAAAAmAmmmmm"
noncomputable def fC1786a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1786b : Tr × Tr := (tieT% scC17 2 3 "AmAAAAq0;tmAtAmmmmmmm", tieT% scC17 2 4 "m")
theorem rC1786 : qC1786.run scC17 [qC1785] aC1786 [fC1786a, fC1786b] = true := by decide +kernel

noncomputable def aC1787 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1787a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1787b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1787 : qC1787.run scC17 [] aC1787 [fC1787a, fC1787b] = true := by decide +kernel

noncomputable def aC1788 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1788a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1788b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1788 : qC1788.run scC17 [] aC1788 [fC1788a, fC1788b] = true := by decide +kernel

noncomputable def aC1789 : Tr := tieT% scC17 2 0 "AmBmBABABAAmBmmmmmmmm"
noncomputable def fC1789a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "m")
noncomputable def fC1789b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1789 : qC1789.run scC17 [] aC1789 [fC1789a, fC1789b] = true := by decide +kernel

noncomputable def aC1790 : Tr := tieT% scC17 2 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmmBmAmmmBmBABmmmmm"
noncomputable def fC1790a : Tr × Tr := (tieT% scC17 2 1 "m", tieT% scC17 2 2 "BmBmm")
noncomputable def fC1790b : Tr × Tr := (tieT% scC17 2 3 "m", tieT% scC17 2 4 "m")
theorem rC1790 : qC1790.run scC17 [] aC1790 [fC1790a, fC1790b] = true := by decide +kernel

noncomputable def aC1791 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBABABAAmBAmBmmAmmBmABmmmmBmAmmmBmBABmmmmm"
noncomputable def fC1791a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1791b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1791c : Tr × Tr := (tieT% scC17 3 5 "AmBAABmBmBmABmAq0;mmmmBABABABAq0;BAtmAmtmmmttABttBAAmmmmmmmABmmmABmmmAmmAmAmmBmABttBAAmmmmmmmABmmmmBmABBAAmmmmmBmAmmmBmABBAAmmmmmBmAmmm", tieT% scC17 3 6 "m")
theorem rC1791 : qC1791.run scC17 [qC1790] aC1791 [fC1791a, fC1791b, fC1791c] = true := by decide +kernel

noncomputable def aC1792 : Tr := tieT% scC17 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmBAAmmmmmmmCABCABCAAmBCAmmmCmmABmCmmmmmCmAmmmmBmCmBAAmmmmmm"
noncomputable def fC1792a : Tr × Tr := (tieT% scC17 3 1 "m", tieT% scC17 3 2 "BmBmm")
noncomputable def fC1792b : Tr × Tr := (tieT% scC17 3 3 "m", tieT% scC17 3 4 "m")
noncomputable def fC1792c : Tr × Tr := (tieT% scC17 3 5 "m", tieT% scC17 3 6 "m")
theorem rC1792 : qC1792.run scC17 [] aC1792 [fC1792a, fC1792b, fC1792c] = true := by decide +kernel

noncomputable def tC170 : Tr := srch% scC17 nC170 "rtrrtttmtt2mm2m0mmt2m0mm2m01mmmtt2tmm1tmm0tmm3mm2t4mm4m3mm1tm4mm0tmmtmmt2t4m2mmt34mmmm1t3mmt4mmm0t4mmt0mmmt3mm4mm02tm4mm1mmt4m2mm2mmttt2t4mm4mm1tm3mm0tm4mmtmm2t4mmm1tmm0tmmt1mm3mmt2t4mm4mm1t4mmm0tmmt2mm3mm2tt4mmmm01tmmtmmt4m2mm4m1mmtt24mm1m0m3m2mm24mm1m0mm2t4mm4mm01tmmtmmt3mm2mmttttmmtm2mmt2ttmmmt1tmmmtt1m0mmmmt2m0mm2m1mmtt2ttmmmt14mm0mm11mm0m4mmt02tmm1tmmmt4mm3mm02tmm1mtmmt4mm4mmtt02m1mm3mm2m1m0mm12tmmtmm0tmmt4mm4mmttttmtmtmmttm1mmt1m03mm2mm1mmtt1tm3mm0mtmm1ttmmm0ttmmmtmtmmt1tmtmm0tmmm1m0mmttt1tmm0mm1m0mmt1m0mm1mmt1tmmt0mmm1m0mmttttmtm01t3mm3m21mmmtm0m3m12mmmtm3tmtm3m2mm2m01tmtm3m0mmmtmtm02mmmtt1tmm0mt3t2m0mtmmm1t232m0mmm0m3tmm2mtmmm0t0m3m12tmmmmmt3tm3m2m01mmm012mtm31m0mm2m1m0mmmtm3m2m1m0mm3tt3m2m0m3m2m0mmtt2m1m0m0mmmmm2t3t2m1m0mmtt2m0m1mmmm2mtmttmmmm1tt30m1m0m23mmm21m0mm0m30mm2m0mmtt0m30m3mm23mm3mmmmm0t0mt3m12mmmtt32mm123mm3mmmmmmrmtt0mq0;mmmttt3m2m0mt2m0mtt3mmmmm2mmmm0mmtmmtt1tmm0mtmm1t2mm3m0mm0tmmtmmt1tmm0tmmmttt1m0mm1m0mm1m0mm1m0mmttt1m0mm1tmm0mm1ttmmtmmt0mm0mtm3mmt1ttmmm0ttmmmt3mm2mmt1m0mttmmm1m0mmtttmttm0mmtt01mmm0mmmttt0tm2mmmt0t0mmmmm0tmmmt0t1mmmtmm0tmmmttt0mm0tmmmt0mmmt0mm0mmttt0mtmm0mtmmt0mm0mmtt0mm0mmttmmmrtttttmttm1mm01t3m2mmt23m1mmmmtmt3mmmttm3m2mm3t0mm2m1m0mtmm02tm32m1mmm1t3mm1m30mtmm2m0mtmmtm3mmttm3mm03tm3m2mm2m1tm3m1mmmtm3m0mmttt0m3m0tmmt3t3m0t2m1mmmt3mm2m1mtmmm1t232m1tmm0mtm2m0mmm31m0tmmt1mm1m3tmm2mtmm1tmm0tmm2tm3mmt3mm1m3tmm2mtmmtmm0t30mtm0m3m2mm12m0mtm3m12mmmmmt3t3mm3tm3m2m1mm2m1tm31mm1mmtm0m3m0mm02tm32m1mmm1t3mm30tm131mm2m1mmmtm30mm2m0mm1tm2m31mm2m1mmtm2m0m30mmmtm3m2mmt3mm3tmt3mm3m0mm2mtm1m0m3m2mmrmtt0mq1;mmmtt3m0mt3mrmtt0mq2;mmmtt3mmmmmm0mmmtm0mmtt01tm3mmmtmm01t3mmt23mmmmtmmtmmt01tmmmtmtmm01tmmmmttt01tmmmm01tmmtmmmt01tmmmtmm01tmmmt3mmmt01tmmtmmtt3mm3mmt3mmm1tmm0mtmmttt01mmt2mmm01mmtmmt01mmm01mmmtt01mmm0mmt0mmttt0mmmmmtttttmt1m0mmt013m2mmm2m1m0mm1t30mm2m1mmm0t3mmm3t3mm23mm1m0mtm3mm2tmtm32m1m0mmm01t3mm1tmm0m3tm3mmtm2m3mmtm3m120mtm3mmmmt1mmt03m2mm3mm33m2mm2m13m1mm0m3m2m1mmttt1m0m3tmm2tmm1tmm0tmmrttttttm0m0m3mmmmmmmmmt1m0mtmm1mmt1mmmt0mmmttt1mm01tmmmm1t3mmm0mtmmt1m0mtmm1tmm0mmttt1tmm0mtmm1tmm0mm1tmmt0mm0mmt1tmm0tmmtmm1tmm0mtmmttt1m0mtmm1m0mmt1m0mm1m0mmtt1mm1mm1mtmmrtttttmtmtt10mmmmmttmm1tmmmtt1t0mm0m2mm0mm1tm0mmtmmtt10mm0mm1mm10mm0mmttt10mm0mm10mm0mmt1mm10mmmtt1mm1mm1tmmmttt10mmm1mmt1mmmmtttttmtmtmmttmmt1mmmtt10tmmtmmtmm1mmt1tmmtmm10mm0mmttt1mm1mmt1mm1mmtt1mmmt1mmmttt1mm1mmt1mmmmttttttttt0q3;q4;0m2mmmmmmtmmttmmtmmttmmtmmtmmrttttttmmmt0tmtmmmt0mm0mmtt0m2m1tmmm0tmmtmmt0tmmt2mmm0mtmmttt0mm0mmt0mmmttmm0mmttt0mmmtmmmtttttmmttm0tmmmtmmtt0mmt0mm0mmtt0mm0mm0mmttt0mmt0mmmtmmttmmtmmtttmmtmmmtttttmttmmmttmmtmmtttmmmtmmttmmtmmtmm"
theorem cC170 : scC17.run [] [qC173, qC174, qC175, qC177, qC178] tC170 nC170 = true := by decide +kernel

noncomputable def tC171 : Tr := srch% scC17 nC171 "rrttttmt4tm2m1mmtm2mm42t34mmm342tmm1m0mtmtmm1mm2m1m0mtmtmm1t4mm41tmm0mm3m2mm0tm40mtmtmm3m0m2mmtm4m3mm12mtm4m1mm0tm43mmmtm4tm3mmmttt2t4mmm41tmm0m4t4m3mmm1t3mmmm1m0tmm40t3mmmm3mmt42m1m0mt4m3m2mmm2m1m0m4t3mmmm42m1m0mm2m1m0mmt41mm2m1mm42mm2mm4t2mm2m1mmt2mm2mmtt42tm3mm1tm4mm0mtmm02tm4mm1mtmmm42t2m41mmm40mm32mmm1tt4mm4m1mm40mm3mm0tm40mtmm3mmt04mmm4tmtm4mm01mmm2t2mm3m4mm1tm1mm0t4mmmt4mm4mmt042t4mm4mm1tm4mmtmm2tm4mm1tmmtmmt44t4m3mmm3m12mmm43m2mmm44m2m1mm4t0mm3m2mm3mm412t42mm3mm3mmt3mm4mm0t4mm4mm4mtmm2t4mm43mmm1t4mm4mm0tmmt4mmmttt42t4mm4mm1tmm0tmmt4m3mmm2tm4mm1tmm0mt4mm4mm42t3mm2mm1t4mm4mm0tmmtm4mm2t3mm43mm3mm1t4mm4mm04mm4tmmtmm4t023tmmm1tmmtmm4mtm3mm2t4mm3mm14mm04mmt4m3mm4mmt23tmmm1tmm0tmm4tm2mmtmm234mmtmm14mm0tmmt42mm3mm4mmt42t3mm4mm1t4mm4mm0tmmtt4mm4m3mm4mt3mmm2t4mm3mm1tm3mm0tmmt4tmmmt4mm4mm42t4mm4mm01ttmm4mmttmmmtm4mm1t2t4mmmtmm23mmm0ttmmmt3mm4mmttttmtm2mmtt41tmmm2m1m0mm42m1mmt2mm0mmt402mmm02mmm402tmm1m4mmm2m0mmttt401mmm2m0mmt24mm40mm1m0mm412mmm2m1mm24t40mm0mm41m0mm30mmmtm4mm41t4mm0m4mmt04mm4mm04m3mm4m3mm1tmm0tmmtmtmmt42tmm1mt0m40tmmm3m2mm0m4m3m2mm02m1mmt43mmm43mm0mm42t4mm4mm1tm4mm0tm4mmtm4mm2tm4mm1tmm0tmmtmmttt42t4mmm1tmm0tmm4mtm0mm2tmm1tmm0tmmtm4mm42tmm1tmm0mtt4mmmm2tm4mm14mm0mt4m3mmmt42m1m0mtmm2m1m0mt4mmm42m1mt0mm0mm24mm1m0mtmmt42tmm1tmm0tmmtm4mm02tmm1tmmtmmtmm42ttmmm1tmm0tmmtmm2tmm1tmm0tmmtmmtttttttz3m1mmmmtmmtt3m1mm31m03mmm12mmmt301mmmtmm30mm1mmtt31tmt3mmmt0mm0mm1tmm0tmmm31tmm0tmmm1tmm0mmtt301mt3mmmm12mm0mm31m0mm1mm301tmmtmmtmm12mm0tmmmttt31tmm0mm1m0mm31tmm0mm1tmm0mmt31m0mm1m0mm31m0mm1mmt31tmm0tmmmt1m0mm01mmm301tmmmm1m0mmrttttmtm2mmtt42m0tmmm2m0mm42m0mmt2mm1mmt412mmm1mm412tmmm0tmmm2m1mmttt41m0mm2m1m0mmt24mm41m0mm0mm42m01mmm2m0mm24t41mm1mm42m1mtmm31mmmtm4mm401t4mm1m4mmt4mm4mmt4mm4m3mm01tmmtmmtmtmmt42tmm01mmt41mm3m2mm4m3m0mm12mm0mt43mmm42mm1mm402t4mm4mm1tm4mmtm4mmtm4mm2tm4mm01tmmmtmmttt42t4mmm01tmmtmm4mtm1mm2tmm01tmmmtm4mm42tmm01tmmmtt4mmmm2tm4mm014mmmt4m3mmmt42m01mmtmm2m01mmt4mmm42m01mmtmm24mm01mmtmmt42tmm01tmmtmmtm4mm12tmmtmm0tmmtmm42ttmmm01tmmtmmtmm2tmm0t1mm1mmtmmtttttttmmmmmt4mm42tmm1tm4mmm2m1mmtt42m1m0mm1tmm0mtmm24mm41mm1mmt42m1mm2m1m0mm424mm1tmm0mm2m1m0mmtt2t4mm4mtmm41ttmmmt0mm0mtmmt1m0mm1m0mtmm4t2m0mm2m1m0mmt02mmtmm2m1m0mmt42tmm1m0mtmm2tmm1tmm0mm42tmm1tmmt0mm0mm2tmm1m0mtmmttttmttmmtmmtt3mtmm31mm1mmt31mmtmm1mmtt31tmtmm0tmmm01tmtmmmtmm31tmmtm0mm1tmm0tmmmtt3t1m0mmm1mm31mm1mm31m0mm1m0mmttt301mmm1m0mm31m0mm1m0mmt31m0mm1mm31mm1mmt31mtmmt1mm1mm31m0mm1m0mmttttmtt2m0mtm2m1mmt2m0m12mtm2mt1mmmm0mmt2mmmtt20mm0mm02t0mmmtmm2mtmmt201mmm0tmmm201tmmmtmm0tmmtmmtttt20m2mm012mmmm2mm20mm0mm20t2mmt2mmmtmtmm0tm2mmtmmt20t1mm1mmt2mm2mm0tm1mmtmm20tmmm0mmttt20tmm2mm0tmmm20tmmm0mmt20mm0mm20mm0mmt20tmmmt0mm0mm20mm0mm"
theorem cC171 : scC17.run [] [] tC171 nC171 = true := by decide +kernel

noncomputable def tC172 : Tr := srch% scC17 nC172 "ututttmt2tm2mtm0mmt2mm12tm2mmtm2mm20mtm2mtm1mmtm02mm21tm2mmm0mtmtm21mmmt221tmmm1t2m1mmmtm0mt2m1mmm1tt21m0m2mtm2m1mm21mm1m0mm2mtt2m1mmmmm2t0m2tm1mm1t2mtm1mm2tm1mm1tmm0mtm2m1mm0mtm2m1tm2mtm1mmm0m2t0mtm2m1mmm1mt0m2t0mm1m0mtm2m1mm1tt2m1tmmmt21mm1m0m2m1mmmm0tmmt2m0tm12m1mmmm2t1mm1m0m1mm1tt12m2m1mmmtt1mmmmm0tmmt12mtm2mtm1mmm2t1mmtt1mmmm1ttt2m1mmmmmt0m0tmtmmmtt0m21mm1m0m2m1mmmmt0mmm0tt120m2mmmmmmutmmmmt2mt21mm1mmm22mmmtt2tmmm2tmmmt22t0mmmtm1mm2tmmtm1mm2tm2m1mmtmmtt2tt12mm20mmm12mm20mmm21tmtmm0tmtmmtmmt1m0mm1mmtt21mmm20mmm21mtmm1mmt2t21m0m1tmm0mm1m0mmmt21mmmm22m1mmmt2t21mm1mm21m0mm0mmt21mmm21mm1mm2t21mm1mm21m0mm1mmt2mm2mmtttmmt2mmt22m1mmt21mm01mmm20mm0m2m1mm2t2mmm2tmmmtt2t2m0mm2m1mmt21mmm1mmt2t21mmmmtmm22mmmt22tm0mmtm0mmt2mm21mmm22t1mm1mmtm1mmtmmttttmtmmttmm1tm10mm01tm0mmmmmtt1t10mt0m1mmm0m1tm0m10mtmmmm1m0mt10mtmmtm0mm10mtmm0tmmttm0mmt0m1m10mm0mmmtm1tm0mt0m1mmt10m10m1mmmmm0tm01tmt1m01m0tm1m0tmt1m010ummmm0ummmummmmmmmmmt01tm1m0tm1m0tm01tm1m0ummmmt1m0ummmm10ummmummm0ummmummmmmmt01mtm01mtm01mtm01uttmmmmmuttmmmmmmmmm10t1m0tm1m0tm10utmmmmm0utmmmmutmmmmmm01t0tm11m0ummmm10ummmm0ummmummmm10t10ummmm0ummmummmummmtm10ummmm0ummmummmummmutmmmm11m0tmtm01ummmummmmmt1m0tm1m0ummmmmt1001ummmummmmm010ummmummmummm1m0ummmm1010ummmummmummm1m0ummmmummmtm1m0tm1m0tm1m0ummmmmm0uttmmmmmtm1tm010tm10ummmm0ummmummmm0t10ummmm0ummmummmummmtm10ummmm0ummmummmm00utmmmmt1mtm01ummmummmmt101ummmummmm10ummmummmummmummmtm10tm1m0ummmmm0t1m0ummmm10ummmummm0ummmummmtm1m0ummmmmt0ummm1m10tm10tmt1m01m0ummmmmmmt001tm1m0ummmmt1m0ummmm10ummmummm0ummmummmmmt01010ummmummm0ummmummm1m0ummmm0ummm10ummmm0ummmummmmmm0t1tm001tm1m0ummmmt1m0ummmm10ummmm0ummmummmmm0t1m0tm10ummmm0ummmummmm10t10ummmm0ummmummmummmtm10ummmm0ummmummmummmtm1m0tm1m0ummmmmummmtm01tmtmmt1m0tm1m0ummmmmt011m0ummmm10ummmm0ummmummmmmmm1mtmtmmmt1t1mmmtmm1mm1ttm10mmmt10t1mm1m0m0mmm0mm0t101mmmm1mm1mmt10mmmt0mmtmmttt1t101mmtmmt0mmm10mmmt1mm1m0mm110tmmt1mm1mmtm0mm10tmmmtmmt1tt10mm0mmmmtttmmmm11mm1mmt1ttmm1mmt1mmm1t10mmm1t0mmmmtmmttt1t10mt1mm10mmm0mm10mt10m1tmtmmmm10mmmmt1mm1mm11tmmtmmtmmt11tmmm1mm1tmm1mmt1tmmt0mmm1tmmtmmttttmttm1mt0mmt1m0mmmtt1m10mmmmmtt1mm1mmt1t0mmmtmm11tm0mmtm0mmt1mm01mm1mmttt1t1m0tmmm1m0mmt10t10mmmm1t0mmmtmm0t1mmmt1mm1m0tmm0mm10mtmm0mt10tmmm0m1tmmtm0mm10mm0mm11t0mmmt01mmm001mmmm1tm0tm1m0mmmt0mm0m1m0mm1t10mtmmt0mm0mm10mtm0mm0mmt0t1t101m0mmm0mt1mmmt1m0mmm10tmmtm1mtmmtmtm0m1mm1mtt10mmmmm1t1mtmmtt1mmmmtt10t1mmmm0m1m0mm1m01t0mmmmmt0m1mmmt1mt0mmmmt1t1mm1mmtmm1t10mm0mm10mmmt1tmmmmttt1t10mmm10m1mmmtmm11mmmt11tmmmm1mmt1tmmtmm1mmttttmt0mmtm0m0mmtuttm11mmm1t1mtmmmttm1mm01mtmt1m01mmm1m010mmtmm1m0tm1m0mmmmtt1mtm1mtmmtm1mmtmmt00tmt0mmmmt0tm0mtm0m0tm0mttm0mtm0mmt0m0tmummmmummmmm0t0tmm0t0mttm0mtm0m0mtummmummmt0mummmummmmtummmummm0mt0m0mt0mtmt0m0mtummmummm0tm0mummmummmt0tm0m0mtummmummmummmmm00ttm00ttm00ttmummmummmmmummmmmtt0ummmm0tummmm00ttm0tummmummmmmmmummmmm0mtt0m0tummmmm0m0m0mm0mt0mtm0mm0tmt0m0mtm0m0mtmt0mummm0ummmummmmt0tm0tm0tm0m0mtummmummmtm0tm0ummmummmmmmt0ummm0tm0ummmtm0ummmtm0ummmummmmm0tt0tm0tmmmt0mt0mtmmmm0t0mmmtm0tmmmtt0mtttt0mmmmmmm0mmutt10tmmmt00t1mm1m1mtmmmm010mtmttmmm0tttttt1mmmmmmmmtt1m00mmm1m0mt1m01mtm01m0mmmm10mm01m0mttm1m0tmmmtt10mm0m1mrmmmmm1mtm0tm011mtmrmmm1tmrmmmtrmmmrmmmmmtt1m0m1m0m10tt1m0mmmmtm1tmmt0t1mrmmmmmt0m1mrmmmmrmmmmmtm01tmmt1m01tm01mt01m0mmm0mtm0mmm0ttm1m01tm01tmrmmmtrmmmrmmmmt0tm1rmmmrmmmm0rmmmt1mrmmm1rmmmrmmmmrmmmtmtm101mtm01tmrmmmtrmmmrmmmmm01t01mtmrmmmm0rmmmtm1rmmmrmmmt01trmmmrmmmtrmmmrmmm1mtmrmmmrmmm1mtm01mtmrmmmmm10t1m0m1mtmmtmm1mtm0tm1m0tmmmmrtt0mt0m0mmmmmmmmt10m0m1mtmmrt0mt1ttmmm0mtmt2mmmmmmmtmmtmmtmtm1mmtmmtt0t0tm0mmtmm0t0t0mtmmt0mmmt0mmmmttmt0mmmmt0tm0mmtm0tmtmm0mm0tmmt0tmmtmm0mtmm0t0ttmm0tmmmtm0tmmm0m0ttmmmt0mtmmttmmmt0ttm0mm0mmtm0mtmmt00t0mm0t0tmmmmt0tm0m0mmmt0t0mt0tm0mummmt0ummmmummm0mtummm0mummmmt0tm0t0ummmmummmmmummm0tm0t0mm0tm0mummmt0ummmmummmm0mtt0t0ummmummmmummm0mt0mummmmmtm0tmtm0t0t0tm0ummmmm0ummmtm0ummmummmmummmmmmtt00ummm00tt0mt0mtummm0mummmmmt0tm0tm0ummmummmmmmtummmt0mt0m0mmmmmmmmt0t0mm0mm0mtmm0t0tmmm0mmtmmttt0t0tmmmmm0mm0tmmmt0mm0mm"
theorem cC172 : scC17.run [] [] tC172 nC172 = true := by decide +kernel

noncomputable def tC173 : Tr := srch% scC17 nC173 "urp0;rrttttmtm14mmmtt41mm1mm41m0mmt1mm2mmt42m1mm2m1mm42tmm1m0tmmm1mmttt42m01mmm1m0mmt142mmm40mm0mm412mm0mm12mm0mm142t42mm2mm41mtmm32mmmttm4mm4m3mm2tm4mmtmm40t4mm4mmt4mm4m3mm0tmmtmtmmt412tmmm0mt42mm3m1mm4m3m1mm2m1m0mt43mmm43mm2mm412t4mm4mmtm4mm0tm4mmtm4mm12tm4mmtmm0mtmmttt412t4mmmtmm0tmm4mtm2mm12tmmtmm0mtm4mm412tmmtmm0mtt4mmmm12tm4mmm0mt4m3mmmt412mm0mtmm12mm0mt4mmm412mm0mtmm124mmm0mtmmt412tmmtmm0tmmtm4mm2tmm1tmm0tmmtmm41t2tmmm2mm0tmmtmm1t2mm2mm0tmmtmmtttttttmmmmmt4mm41tm2mmm1mmtt41tmm0mm2m1m0mtmm142mm2mm4mmt412mmm12mm0mm4124mmm0mm12mm0mmtt1t42mm2mm42mm2tmmm4t0mm0mtmmt0mm0mtmm4t12mm0mm12mm0mmt012mmmtmm12mm0mmt41t2mm2mm0mtmm12tmmm0mm41t2mmmt0mm0mm1t2mm2mm0mtmmttttmttmmtmmtt3mtmm30mm01mmmt30mmtmm03mmmtt301tmtmmtmmm1tmtmm0mtmm301tmmtmmm0t1mm1mmmtt3t01mmmm01mmm30mm0mm301mmm01mmmttt31m0mm01mmm301mmm01mmmt301mmm01mmm30mm0mmt301mmmt0mm0mm301mmm01mmmttttmttm3m1mm31tmm0tmmtmtm1mm1t3m21mmmtmm0tmmmtttt3t1m0m3mm0mm1mt0mtmm0mm31mm1mm3t1mmmm3mm3tmmtm1mmtt31tm23mmm0tmmm1tmmtm0mm31t3tmm2mmm0t0mmmt3mm3mm0t1mm1mmtm2mmtt301mm3m2mm1m0m32mmm313mm0mm01mmm31ttmmmt0mm0mm1tmm0mmttt301tm3mmtmmtmm1m0mm301tmmm3mm1m0mmt3t01mm3mm1m0mm1m0mtmm31m0mm1m0mtmmtt31m0mm1m0mm31m0mm1m0mm31m0mtmm1m0mtmmttttmmt2m0tmtmmmt20mm0mm20mm02mmmttt2t0mmm0mm20mmm20mtm2mm0tmmmt20tmmtmm0tmmm20mmmttt20mm0mm20mmm2tmmtmmt20mm0mm20mm0mmrttttmt20t2mmmmmtm2mmtt20m2mmm20mtmm0mmt20tmmtm1mm0mtmm20mtmm0m21mmmttt2t0mt2mmm0mmtt0mmm0mm20tmmm0mmt20m2mm0m2mm20mm01mmmt20tmmtmm0mt2mm1mm20mtmm0tmmtmmttt20mtmm0mtmm20mtmm0mm2t0mm0mmt0mm0mmt2t0mm0mmt0mmm2t0mmmtmmttttttmmmtm2mmt20t1mmmmtmt0mmm20tmmmt0mm0m2mmttt20mmtmm20mm0mm20mtmmt0mm0mmt20mtmm0mtmm20mm0mmttt20mm0mm20mm0mm2t0mm0mmtmmt2tmmtmm2tmmtmmtttttmtmmtmtmmttm1mmt1mm1tmmmtt1mm1mmt1mm1mmtttmm1mmttmmmttttmtt1tm1m0mmm10mtt1mm1m0mtm1mm0mt1mt0mmmmt10mmm10mt10mmm0m11mtmmm0tm1mmmt11mm0t1mtmt1m0mmm1mmt10mt1mt1mmmmt10mmm0m11m0mmm1m0ttmmm1mt1mtmmt1m0mmmt1t1m0mmmt10mmmmmttm1mmt1mm1t11mm0m1mm1m01mmm1tm0mmmtt1t01mmtmmt1mm01tmm1mm1mmtt10tmmm01mmm100mmm0t1m0tmmm1m01mmmm10ttm1m0mmtmt0mmmtm1m0mmt00tmm1tm1m0mmt1m0tmt1mmmm0m1tmmtt1mm10mm0tmmm1m0mtm1m0mmt1mm1m0tmmm01t0mmt0mmm0mtt10mmm1mmmt10mm0t01mtm1mmm10mm010mtmmtm0mmmm01m1t0mmmt0tt1m0mmmmt10tm1m0mmmm10t1m0mtmmmm0tm10mmmm0mt10mtm0m1mm0ttt0mmmmmtmm0m11m0mtt10m0mmm0m1t1m0mummmmmt1mmmm1m1m0tmt1mm01t1m01tm0t1m0ummmm1m0ummmmmmm1m01m0t10mmmmmmtm10tmmmm1mmmt11tmmt0t1mm1m0mm1mtm0mmt01m0mm1m0mm0m1mm01tm10mmmtmt1mm10mmmt101tmtmmmt1mm1mtm1m0mm10tmtmm0tmmtm1mtt1m0mmmmt0mt10mm01m0t10mmmtmmmm0t11mm10mm0mtm1m0mmm110tm1m0mmmt0mm0t101m0m0mtm1mm1m0tmtmmm0mm10mm0tmt1mmmtm1mm1mmt1mm10mm0tm1m0tmt1m0mmmmm0mt10mt10mtm1m01m0mtm1m0mmm01m0mmt10mmm10tm10mtm10mummmmmt1m0mm10tm1m0ummmmm0tm10mummmm1m0tmummmm0mtm10mtm10mummmmm10m0mt1mt1m0tm1m0ummmmm10mm00mt1mummm1mummmtm1m0ummmm1m1t0m0mmm0tt1m0mummmmmtt10ummmm0ummmummm10ummmummmummmt10mummm0ummmummm0m1ummmummm0mt10t10mt10mummm0mummm0m1ummmummmm0m1t1m0mummmmt10mummmm10mummm0mummmummm0mt10mt10ummmummm0mummm10ummmummm0mummmm10t10mummmm10ummmummm0mummmummm0mt10mummmm10ummmummm0mummmummm0m10t1t0mmtt0mmmmtmtmmmtm1tm0m10mttm10mummmmt10ummmummm0mummm1ummm0mummmmm0tt1tm0mm0m1mtm0mmtt10mm0m10mm0m1m0mmmmmttm01mtm1m0tm1m0mmm11mmm10ttm1m0mmmm0tt10tmmm0t10mm0mummmmtm1m0ummmm10mtm1m0mmummmmtt10mmm01mtm1m0ummmmmt10tm1m0ummmmm010tummmummmtmummmt0ummmummmummm0tm1mummmm10t10mm0mummmmmummmtt10m0m11m0mt1m0m1m0mtummmummmm10mt10mtummm10mummmummmummmt10m10mummm0mummm0m10mummm0mummmmummm0mummmmmt110m10mmtmtmmt0mmt0m1m0mmm0m11tmt0m1mmm0mmm1mm101tmmtmmt1mmtt0mmmm0t10mtmm10mmt0mmmtmm1tmt1mmmt10tmmm0t0mmmtm1mmt1m0mmmt1t1t01mmm0tt1mmmmt1mm0mm0tm10mtmmmt01mmm1t0mm01mmm0mm1tt0m1mmmm0ttt0m1m1mmmmmt1tm0mm0mm1tmm0mmt10mt10mmm0m1t1mmmmt0mmm10tmmt10tmmmm1m0mmt0mm0m10mmm1ttt0m1mmm1mm1m0mmttt10m0mm0m1mmm1mm10mm0mmttt1t01tmmm1mm011mmmt0mmmt10mm0mm10mm0mm101t1mmmtmmtmmt10mmm1mmt1t1m0mm1mtmmt1mm1mm11mm1mmt1t1mmtmmt0mm1mm1tmmtmmp1;"
theorem cC173 : scC17.run [nC171, nC172] [] tC173 nC173 = true := by decide +kernel

noncomputable def tC174 : Tr := srch% scC17 nC174 "urtttmt2mtmm2t0tmm2mm0m2tmm1tmm0mtmtmmt0tmmm0mt0tmmmttt21mmmmmmtt2t0mm01mmtm1mm0tmmm2t0mt21mm1m0mtm1mm1t22mmmm0m2mm0m1m0mm0tmmt21m0mtmmtmm21m0mm1mtmmt20t1mm1tmmmt1mm2m1mm0tmt2mmmtm1mm20t1mm10mmmt1t2mmm0mmt1mm2m1mm0tmmt21mmm1mtmmttt20tt2mmmmt12mm0mm12mmm0tmmt21mmm1mm20tmmt1mmtt1mmmm0mtmm2t0tmmt2mm0mm0mt2mm2mm0tmmttmm2mmtt20mt2mmm0m1mm20mtmm0m2mm20mtmm0mmrttttmtm0t31mmm31mmm3tm3mmmttttt0m33mmm30mm1mm1m3mm30mmm3mmt0mm3mmtt013tm3mmm3tmmm3mm0t3123mmm3mm1mm31mmm3t2mmtm3mmtmmtt301mm3m2mm0m3m1mm3012mmmm0mm30t1mm1mmtmm0t1mmmtmmttt301tmmmtmm01mmm301tmmm2mm01mmmt031mm1mm3t3mmmtmm301mmm01mmmtt301mmtmm1m0mm30mm0mm30tmmtmm0tmmtmmttttmtm1mtm30m3mmmtttt1m0m3tt3mm3mmmm1m3mm1mm31mmmt31mmm31mmmtt31tmm0mm1mtmm31t2mmm0tmmt3mmm1tmmt0mm0mmtt1m30m3m1mm0m3mm31mm1mm31tmm0mtmm1m0mmttt31tmm0mtmm1m0mtmm31m0mtmm0mmt13mm3t0mmm0mm301mmm1m0mmtt31m0mm1m0mm31m0mm1m0mm31m0mtmm1m0mmtttttttt20mmq0;2m0mm2mmmmmt201mmmm2mmttt0mm2mm20mmmt20mmm2mmttt20mmm2mm2tmmmt2mm2mmttttmtt1tm0mmmt1mmm1mmttmtmmt1mm1t1mmtmm0mmttt11mmm1tmmmt1mmmt1tmmm1tmmmttt1mm1mmt1mmmt1mmmtttttmtm1tm01mmmmsttt0m2mq1;mmmtmmttmmmttt1mm1mm1mmt1mm1tm0mmtm1mmttt1t1mmmt1m0mm0m1mm1t0mm01mmmt1mmmt11m0mt0mmt1mmmt0m1tm1mmmt0m110m1mm0m1mm0mmm11mmmt1tm0mmtm0mm1t1mtmm1mmtt0mmmmttt1t1m0mm1m0mm1tmmtmm1tmmtmmt1tm1mmm1tmmmt1t1mmmtmm1tmmtmmurtttmttm02tmmmmtt20m2mm0mm2mm20mm0mmttt20mm0mm20m20mmtmm0m2mm20tmmtm21mmm0tmmtmmt2t0m21mmm0m1mm0tmmt2mmm20mtt2mm2mm2mm0mtmmttt20mtmm0mm20m21mmm0mtmmt20mtmm0m2mm20mm0mmt20mmt0mm0mm2t0mmmtmmtttttttt2mm2mmmmmtmmt2mmtt2t0mmmm2mm20mmmtt2t0mm0mm0tmmm20tmmmtmmt2t0mm0mmt0mmm20mtmm0mmtt20tmmtmmt0mm0mm2t0mm0mmt0mm0mmt2tmm0mm20mmtmmttttmtttmmmmtttmmmt1tmmm1tmmmttt1mmm1tmmmt1mmmtttmmtmmtmmrrttttmtmt31m0mmm30mmmtt31mmm3m1mmt3m1mm1m3mmtt3t1m0mm0m31mmmt1mm1m0mmt3t1m0mt0mmm1mmt0mm1mm31m0mm0mmt31m0mtmm1m0mm31tmm0mtmm1m0mmttt31m0mtmm1m0mm31m0mtmm1m0mmt31m0mm1m0mm31m0mm1m0mmtt31m0mm1m0mm30mm1mm31m0mm1m0mmttttmtmtmmtt0mm30mmmt30mmm31mm0mmtt3t1m0mm0mmt1mm1mmtt0m3mm31mmm31mm1mmt31m0mm1m0mm31m0mm1m0mmttt3t1m0mm1mm0mm30mm1m0mmt31m0mm0mm31mm0mmtt31mm0mm31mm1mm31m0mm0mmttttttt2mq2;mmmtmmtt2mmmt2mmmtt2mm2mmt2mm2mmttt2mm2mmtmmt2mm2mmrttttmtmtmmtt1mm31mmmt31mmm30mm1mmtt3t01mmm1m0mmt0mm0mmtt1m0m3mm30mmm30mm0mmt301mmm01mmm30tmmm0tmmmttt3t0mm0mm1m0mm31m0mm0mmt30mm1m0mm30mm1mmtt30mm1m0mm30mm0mm30mm1mmtttmtmt31mmm3mmttt3mm31mmmt3t1mmm1mm31mm1mmt31m0mtmm1m0mm31m0mtmm1m0mmttt3t1m0mm1mmt1m0mm0mm31m0mm1mmt31m0mm1m0mm31m0mm1m0mmtt31m0mm1m0mm31mm1mm31m0mm1m0mmttttmtmmtttmmmtm2mmtt2tmmm2mmt2mmmttt2mm2mmtmmt2mm2mmttttmttttmmmmmttm1mmttmmmtttmmtmmtmmtttmmtmmtmmtttttttt0q3;q3;00ttmmmmmmmmmtttmt0t00tmt00tmt000ummmummmmmmmmmmmmmmm0t00ttmtmummmmttm0tm0tmtm0tmmmmmtt00mtttm0m0tmmmmmt0tm0t0tmmmmtmtm00mummm0ummmmm0t0mt0mt0mummmmmmt0t0t0ummmm0mummmtm0ummmm0mt0ummmummmmtm00ummmmm0mt00mmmmmmtmmtmmmttt0mm0tmmm0tmmmt00mmm0tmmmttt0mmm0mmtmm"
theorem cC174 : scC17.run [] [qC1717, qC1718, qC1719, qC1723] tC174 nC174 = true := by decide +kernel

end AK
