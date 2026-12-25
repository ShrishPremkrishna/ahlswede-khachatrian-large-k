import Cert.TP0

/-! # The search tree of box P, part 7, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aP176 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP176a : Tr × Tr := (tieT% scP 5 1 "EDmmm", tieT% scP 5 2 "m")
noncomputable def fP176b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP176c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP176d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP176e : Tr × Tr := (tieT% scP 5 9 "ADmmm", tieT% scP 5 10 "m")
theorem rP176 : zP176.run scP [] aP176 [fP176a, fP176b, fP176c, fP176d, fP176e] = true := by decide +kernel
theorem sP176 : zP176.trans qP176 = true := by decide +kernel

noncomputable def aP177 : Tr := tieT% scP 5 0 "ABCAmAmEEmEmBmCmBmCmEmDmmmDmmEBBAmEmBAmEmCmmmmmmm"
noncomputable def fP177a : Tr × Tr := (tieT% scP 5 1 "CEmmm", tieT% scP 5 2 "m")
noncomputable def fP177b : Tr × Tr := (tieT% scP 5 3 "Emm", tieT% scP 5 4 "m")
noncomputable def fP177c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP177d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP177e : Tr × Tr := (tieT% scP 5 9 "ABmmm", tieT% scP 5 10 "m")
theorem rP177 : zP177.run scP [] aP177 [fP177a, fP177b, fP177c, fP177d, fP177e] = true := by decide +kernel
theorem sP177 : zP177.trans qP177 = true := by decide +kernel

noncomputable def aP178 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP178a : Tr × Tr := (tieT% scP 5 1 "DCmmm", tieT% scP 5 2 "m")
noncomputable def fP178b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP178c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP178d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP178e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP178 : zP178.run scP [] aP178 [fP178a, fP178b, fP178c, fP178d, fP178e] = true := by decide +kernel
theorem sP178 : zP178.trans qP178 = true := by decide +kernel

noncomputable def aP179 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmEBBAmEmBAmEmCmmmmmmm"
noncomputable def fP179a : Tr × Tr := (tieT% scP 5 1 "CEmmm", tieT% scP 5 2 "m")
noncomputable def fP179b : Tr × Tr := (tieT% scP 5 3 "Emm", tieT% scP 5 4 "m")
noncomputable def fP179c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP179d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP179e : Tr × Tr := (tieT% scP 5 9 "ABmmm", tieT% scP 5 10 "m")
theorem rP179 : zP179.run scP [] aP179 [fP179a, fP179b, fP179c, fP179d, fP179e] = true := by decide +kernel
theorem sP179 : zP179.trans qP179 = true := by decide +kernel

noncomputable def aP180 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP180a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP180b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP180c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP180d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP180e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP180 : zP180.run scP [] aP180 [fP180a, fP180b, fP180c, fP180d, fP180e] = true := by decide +kernel
theorem sP180 : zP180.trans qP180 = true := by decide +kernel

noncomputable def aP181 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP181a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP181b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP181c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP181d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP181e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP181 : zP181.run scP [] aP181 [fP181a, fP181b, fP181c, fP181d, fP181e] = true := by decide +kernel
theorem sP181 : zP181.trans qP181 = true := by decide +kernel

noncomputable def aP182 : Tr := tieT% scP 1 0 "Amm"
noncomputable def fP182a : Tr × Tr := (tieT% scP 1 1 "m", tieT% scP 1 2 "m")
theorem rP182 : zP182.run scP [] aP182 [fP182a] = true := by decide +kernel
theorem sP182 : zP182.trans qP182 = true := by decide +kernel

noncomputable def aP183 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP183a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP183b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP183c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP183 : zP183.run scP [] aP183 [fP183a, fP183b, fP183c] = true := by decide +kernel

noncomputable def aP184 : Tr := tieT% scP 4 0 "ADAmAmDmDmDmCAmBBmCmBmCmBmCmDmAmBmCmAAmmmBCmBCmBCmDmAmBAmmmmmmBAmBmCBmCBmCDmAmBmCAmmmmmmAmBCBCBCDmAmCAmmmmmmmmmBAmAmCAmBmCmBmCmBmCmDDDABmCmDmmBAmmCAmmAADBmmBmmDDmmmDDmCBmmmmAmBmCmAmmmmBmCBmCBmCAmDDDABmCDmmmBAmmCADAmmAmmDDmBCmmmmADmmmAmBmCAmmmmmmmmCAmAmBCmBCmBCmAmDDDACmBDmmmCAmmBADAmmAmmDDmCBmmmmADmmmAmCmBAmmmmmmmmBCBAmCBAmCDDDADmmBACmmACDAmmAmmDmmCDDmBmCmmmmCAmADmmmmAmBAmAmmmmmmmmmmmAAAABBmBmBmCCmCmCmDDmDmDmDmBmCmDmAmBmmDDDBmCmBmCmmmmmCCCDmmmmmBBBCCmCmCmDmmmmmmBBmBmBmACmmmmmmm"
noncomputable def fP184a : Tr × Tr := (tieT% scP 4 1 "DmBmCmBmm", tieT% scP 4 2 "m")
noncomputable def fP184b : Tr × Tr := (tieT% scP 4 3 "ADmCmmm", tieT% scP 4 4 "ADmCmmm")
noncomputable def fP184c : Tr × Tr := (tieT% scP 4 5 "ADmBmmm", tieT% scP 4 6 "ADmBmmm")
noncomputable def fP184d : Tr × Tr := (tieT% scP 4 7 "Amm", tieT% scP 4 8 "ABAmCmmCmmAAABBmBmCCmCmBmCmABmCmq0;mmmmmm")
theorem rP184 : zP184.run scP [zP183] aP184 [fP184a, fP184b, fP184c, fP184d] = true := by decide +kernel
theorem sP184 : zP184.trans qP184 = true := by decide +kernel

noncomputable def aP185 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP185a : Tr × Tr := (tieT% scP 2 1 "m", tieT% scP 2 2 "m")
noncomputable def fP185b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP185 : zP185.run scP [] aP185 [fP185a, fP185b] = true := by decide +kernel
theorem sP185 : zP185.trans qP185 = true := by decide +kernel

noncomputable def aP186 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEEmEmEmAmCmDmBmEmAmmmDDCmBmDCmBmEmmmmmDEmmmBBBAmCDmmDmmmmmAAAABmmmmmm"
noncomputable def fP186a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP186b : Tr × Tr := (tieT% scP 5 3 "CADmmmm", tieT% scP 5 4 "m")
noncomputable def fP186c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP186d : Tr × Tr := (tieT% scP 5 7 "CmAmm", tieT% scP 5 8 "m")
noncomputable def fP186e : Tr × Tr := (tieT% scP 5 9 "CmAmm", tieT% scP 5 10 "m")
theorem rP186 : zP186.run scP [] aP186 [fP186a, fP186b, fP186c, fP186d, fP186e] = true := by decide +kernel
theorem sP186 : zP186.trans qP186 = true := by decide +kernel

noncomputable def aP187 : Tr := tieT% scP 5 0 "ABCAmAmDmmmBBBAmEmmmmmm"
noncomputable def fP187a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP187b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP187c : Tr × Tr := (tieT% scP 5 5 "Amm", tieT% scP 5 6 "m")
noncomputable def fP187d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP187e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP187 : zP187.run scP [] aP187 [fP187a, fP187b, fP187c, fP187d, fP187e] = true := by decide +kernel
theorem sP187 : zP187.trans qP187 = true := by decide +kernel

noncomputable def aP188 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEEmEmEmAmDmCmBmEmAmmmEmmDAmCCDmBmAmCDmBmEmmmmmmBBBAmCDmmDmmmmmAAAADmmmmmm"
noncomputable def fP188a : Tr × Tr := (tieT% scP 5 1 "DCmmm", tieT% scP 5 2 "m")
noncomputable def fP188b : Tr × Tr := (tieT% scP 5 3 "DACmmmm", tieT% scP 5 4 "m")
noncomputable def fP188c : Tr × Tr := (tieT% scP 5 5 "DmAmm", tieT% scP 5 6 "m")
noncomputable def fP188d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP188e : Tr × Tr := (tieT% scP 5 9 "DmAmm", tieT% scP 5 10 "m")
theorem rP188 : zP188.run scP [] aP188 [fP188a, fP188b, fP188c, fP188d, fP188e] = true := by decide +kernel
theorem sP188 : zP188.trans qP188 = true := by decide +kernel

noncomputable def aP189 : Tr := tieT% scP 5 0 "ABCAmAmDmmmEmmm"
noncomputable def fP189a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP189b : Tr × Tr := (tieT% scP 5 3 "Emm", tieT% scP 5 4 "m")
noncomputable def fP189c : Tr × Tr := (tieT% scP 5 5 "Amm", tieT% scP 5 6 "m")
noncomputable def fP189d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP189e : Tr × Tr := (tieT% scP 5 9 "Amm", tieT% scP 5 10 "m")
theorem rP189 : zP189.run scP [] aP189 [fP189a, fP189b, fP189c, fP189d, fP189e] = true := by decide +kernel
theorem sP189 : zP189.trans qP189 = true := by decide +kernel

noncomputable def aP190 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP190a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP190b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP190c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP190 : zP190.run scP [] aP190 [fP190a, fP190b, fP190c] = true := by decide +kernel

noncomputable def aP191 : Tr := tieT% scP 4 0 "ACBAmAmDAmBmDmBmDmBmDmCmCmCAmBmDmAmmABmDmCmCmmBAmmDAmmAACmCBmmmCmCAmCmmmCmCBDmmmmAmBmDBmDBmDCmCmCAmBmDAmmmABmDmmBAmmDAACmCmmCmCAmmmCmCBDmmmmACmAmmmmmmDAmAmAmBDmBDmBDmCmCmCAmBAmmmADmBmmBADmACmCmmCmCAmmmDmCmCBmDmmmDmACmAmmmmmmAmAmBDBDBDAmCmCmCAmBAmmmBADmmADCmACmmmCmAmmDCmCBmDmmmmDAmACmAmmmmmmmmmmCCCAmDAmBAmBmDmBmDmBmDmCAmBmDmAAmmmmBDmBDmBDmAmCAmBAmmmmmmmBAmBmDBmDBmDAmCAmBmDAmmmmmmmBDBDBAmDCAmAmBAmmmmmmmmmmmmmAAAACCBmmCBmmBBmBmBmDDmDmDmCmABmDmCmCmmBmDmBDmmDmmDDDCmBmDBmmmmmmBBBDDmDmDmCmDmBDmmmmmmmCCCBBmBmBmDmmmmmmCCmCmABmmmmmmm"
noncomputable def fP191a : Tr × Tr := (tieT% scP 4 1 "BDmmDmCmm", tieT% scP 4 2 "m")
noncomputable def fP191b : Tr × Tr := (tieT% scP 4 3 "ACAmDmmmm", tieT% scP 4 4 "ACDmmmm")
noncomputable def fP191c : Tr × Tr := (tieT% scP 4 5 "ABAmDmmDmmAAABBmBmDDmDmBmDmABmDmq0;mmmmmm", tieT% scP 4 6 "m")
noncomputable def fP191d : Tr × Tr := (tieT% scP 4 7 "ACAmBmmmm", tieT% scP 4 8 "ACBmmmm")
theorem rP191 : zP191.run scP [zP190] aP191 [fP191a, fP191b, fP191c, fP191d] = true := by decide +kernel
theorem sP191 : zP191.trans qP191 = true := by decide +kernel

noncomputable def aP192 : Tr := tieT% scP 2 0 "ABmmm"
noncomputable def fP192a : Tr × Tr := (tieT% scP 2 1 "Bmm", tieT% scP 2 2 "m")
noncomputable def fP192b : Tr × Tr := (tieT% scP 2 3 "m", tieT% scP 2 4 "m")
theorem rP192 : zP192.run scP [] aP192 [fP192a, fP192b] = true := by decide +kernel
theorem sP192 : zP192.trans qP192 = true := by decide +kernel

noncomputable def aP193 : Tr := tieT% scP 5 0 "ABCAmAmDEEmEmCmDmCmDmBmEmCmBmDmAmEmCmBmDmAmmmEmmEAmCCEmBmAmCEmBmDmmmmmmBBBAmCEmmEmmmmmAAAABmmmmmm"
noncomputable def fP193a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP193b : Tr × Tr := (tieT% scP 5 3 "EACmmmm", tieT% scP 5 4 "m")
noncomputable def fP193c : Tr × Tr := (tieT% scP 5 5 "EmAmm", tieT% scP 5 6 "m")
noncomputable def fP193d : Tr × Tr := (tieT% scP 5 7 "EmAmm", tieT% scP 5 8 "m")
noncomputable def fP193e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP193 : zP193.run scP [] aP193 [fP193a, fP193b, fP193c, fP193d, fP193e] = true := by decide +kernel
theorem sP193 : zP193.trans qP193 = true := by decide +kernel

noncomputable def aP194 : Tr := tieT% scP 5 0 "ABCAmAmDmmmEmmm"
noncomputable def fP194a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP194b : Tr × Tr := (tieT% scP 5 3 "Emm", tieT% scP 5 4 "m")
noncomputable def fP194c : Tr × Tr := (tieT% scP 5 5 "Amm", tieT% scP 5 6 "m")
noncomputable def fP194d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP194e : Tr × Tr := (tieT% scP 5 9 "Amm", tieT% scP 5 10 "m")
theorem rP194 : zP194.run scP [] aP194 [fP194a, fP194b, fP194c, fP194d, fP194e] = true := by decide +kernel
theorem sP194 : zP194.trans qP194 = true := by decide +kernel

noncomputable def aP195 : Tr := tieT% scP 5 0 "ABDmmmm"
noncomputable def fP195a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP195b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP195c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP195d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP195e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP195 : zP195.run scP [] aP195 [fP195a, fP195b, fP195c, fP195d, fP195e] = true := by decide +kernel
theorem sP195 : zP195.trans qP195 = true := by decide +kernel

noncomputable def aP196 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmDCmmmmmmm"
noncomputable def fP196a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP196b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP196c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP196d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP196e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP196 : zP196.run scP [] aP196 [fP196a, fP196b, fP196c, fP196d, fP196e] = true := by decide +kernel
theorem sP196 : zP196.trans qP196 = true := by decide +kernel

noncomputable def aP197 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP197a : Tr × Tr := (tieT% scP 5 1 "CDmmm", tieT% scP 5 2 "m")
noncomputable def fP197b : Tr × Tr := (tieT% scP 5 3 "CAmmm", tieT% scP 5 4 "m")
noncomputable def fP197c : Tr × Tr := (tieT% scP 5 5 "ADmmm", tieT% scP 5 6 "m")
noncomputable def fP197d : Tr × Tr := (tieT% scP 5 7 "Cmm", tieT% scP 5 8 "m")
noncomputable def fP197e : Tr × Tr := (tieT% scP 5 9 "Cmm", tieT% scP 5 10 "m")
theorem rP197 : zP197.run scP [] aP197 [fP197a, fP197b, fP197c, fP197d, fP197e] = true := by decide +kernel
theorem sP197 : zP197.trans qP197 = true := by decide +kernel

noncomputable def aP198 : Tr := tieT% scP 5 0 "ACBmmmm"
noncomputable def fP198a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP198b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP198c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP198d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP198e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP198 : zP198.run scP [] aP198 [fP198a, fP198b, fP198c, fP198d, fP198e] = true := by decide +kernel
theorem sP198 : zP198.trans qP198 = true := by decide +kernel

noncomputable def aP199 : Tr := tieT% scP 5 0 "ABCAmAmEDmmmDmmBBBAmDCmmmmmmm"
noncomputable def fP199a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP199b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP199c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP199d : Tr × Tr := (tieT% scP 5 7 "AEmmm", tieT% scP 5 8 "m")
noncomputable def fP199e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP199 : zP199.run scP [] aP199 [fP199a, fP199b, fP199c, fP199d, fP199e] = true := by decide +kernel
theorem sP199 : zP199.trans qP199 = true := by decide +kernel

noncomputable def aP200 : Tr := tieT% scP 5 0 "ABCAmAmDCmDmCmDmBmCmDmBmEmmmDmmBBBAmCDmmmmmmm"
noncomputable def fP200a : Tr × Tr := (tieT% scP 5 1 "Dmm", tieT% scP 5 2 "m")
noncomputable def fP200b : Tr × Tr := (tieT% scP 5 3 "DAmmm", tieT% scP 5 4 "m")
noncomputable def fP200c : Tr × Tr := (tieT% scP 5 5 "Dmm", tieT% scP 5 6 "m")
noncomputable def fP200d : Tr × Tr := (tieT% scP 5 7 "ACmmm", tieT% scP 5 8 "m")
noncomputable def fP200e : Tr × Tr := (tieT% scP 5 9 "Dmm", tieT% scP 5 10 "m")
theorem rP200 : zP200.run scP [] aP200 [fP200a, fP200b, fP200c, fP200d, fP200e] = true := by decide +kernel
theorem sP200 : zP200.trans qP200 = true := by decide +kernel

noncomputable def aP201 : Tr := tieT% scP 3 0 "ABAmAmCmmCmmAAAABmmmmmm"
noncomputable def fP201a : Tr × Tr := (tieT% scP 3 1 "BmCmm", tieT% scP 3 2 "m")
noncomputable def fP201b : Tr × Tr := (tieT% scP 3 3 "m", tieT% scP 3 4 "m")
noncomputable def fP201c : Tr × Tr := (tieT% scP 3 5 "m", tieT% scP 3 6 "m")
theorem rP201 : zP201.run scP [] aP201 [fP201a, fP201b, fP201c] = true := by decide +kernel
theorem sP201 : zP201.trans qP201 = true := by decide +kernel

noncomputable def aP202 : Tr := tieT% scP 5 0 "ADBmmmm"
noncomputable def fP202a : Tr × Tr := (tieT% scP 5 1 "Cmm", tieT% scP 5 2 "m")
noncomputable def fP202b : Tr × Tr := (tieT% scP 5 3 "m", tieT% scP 5 4 "m")
noncomputable def fP202c : Tr × Tr := (tieT% scP 5 5 "m", tieT% scP 5 6 "m")
noncomputable def fP202d : Tr × Tr := (tieT% scP 5 7 "m", tieT% scP 5 8 "m")
noncomputable def fP202e : Tr × Tr := (tieT% scP 5 9 "m", tieT% scP 5 10 "m")
theorem rP202 : zP202.run scP [] aP202 [fP202a, fP202b, fP202c, fP202d, fP202e] = true := by decide +kernel
theorem sP202 : zP202.trans qP202 = true := by decide +kernel

noncomputable def aP203 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmCEmmmmmmm"
noncomputable def fP203a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP203b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP203c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP203d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP203e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP203 : zP203.run scP [] aP203 [fP203a, fP203b, fP203c, fP203d, fP203e] = true := by decide +kernel
theorem sP203 : zP203.trans qP203 = true := by decide +kernel

noncomputable def aP204 : Tr := tieT% scP 5 0 "ABCAmAmDEmmmEmmBBBAmECmmmmmmm"
noncomputable def fP204a : Tr × Tr := (tieT% scP 5 1 "Emm", tieT% scP 5 2 "m")
noncomputable def fP204b : Tr × Tr := (tieT% scP 5 3 "EAmmm", tieT% scP 5 4 "m")
noncomputable def fP204c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP204d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP204e : Tr × Tr := (tieT% scP 5 9 "ADmmm", tieT% scP 5 10 "m")
theorem rP204 : zP204.run scP [] aP204 [fP204a, fP204b, fP204c, fP204d, fP204e] = true := by decide +kernel
theorem sP204 : zP204.trans qP204 = true := by decide +kernel

noncomputable def aP205 : Tr := tieT% scP 5 0 "ABCAmAmECmEmCmEmBmCmEmBmDDmDmDmAmEmCmBmDmAmmmDmmEAmCCEmBmAmCEmBmDmmmmmmBBBAmCEmmmmmmm"
noncomputable def fP205a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP205b : Tr × Tr := (tieT% scP 5 3 "EACmmmm", tieT% scP 5 4 "m")
noncomputable def fP205c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP205d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP205e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP205 : zP205.run scP [] aP205 [fP205a, fP205b, fP205c, fP205d, fP205e] = true := by decide +kernel
theorem sP205 : zP205.trans qP205 = true := by decide +kernel

noncomputable def aP206 : Tr := tieT% scP 5 0 "ABCAmAmDEEmEmCmDmCmDmBmEmCmBmDmAmEmCmBmDmAmmmEmmEAmCCEmBmAmCEmBmDmmmmmmBBBAmCEmmmmmmm"
noncomputable def fP206a : Tr × Tr := (tieT% scP 5 1 "ECmmm", tieT% scP 5 2 "m")
noncomputable def fP206b : Tr × Tr := (tieT% scP 5 3 "EACmmmm", tieT% scP 5 4 "m")
noncomputable def fP206c : Tr × Tr := (tieT% scP 5 5 "Emm", tieT% scP 5 6 "m")
noncomputable def fP206d : Tr × Tr := (tieT% scP 5 7 "Emm", tieT% scP 5 8 "m")
noncomputable def fP206e : Tr × Tr := (tieT% scP 5 9 "ACmmm", tieT% scP 5 10 "m")
theorem rP206 : zP206.run scP [] aP206 [fP206a, fP206b, fP206c, fP206d, fP206e] = true := by decide +kernel
theorem sP206 : zP206.trans qP206 = true := by decide +kernel

noncomputable def aP207 : Tr := tieT% scP 4 0 "ABCDmmmmm"
noncomputable def fP207a : Tr × Tr := (tieT% scP 4 1 "Cmm", tieT% scP 4 2 "m")
noncomputable def fP207b : Tr × Tr := (tieT% scP 4 3 "Amm", tieT% scP 4 4 "m")
noncomputable def fP207c : Tr × Tr := (tieT% scP 4 5 "Amm", tieT% scP 4 6 "m")
noncomputable def fP207d : Tr × Tr := (tieT% scP 4 7 "Amm", tieT% scP 4 8 "m")
theorem rP207 : zP207.run scP [] aP207 [fP207a, fP207b, fP207c, fP207d] = true := by decide +kernel
theorem sP207 : zP207.trans qP207 = true := by decide +kernel

noncomputable def aP208 : Tr := tieT% scP 4 0 "ABCAmBmCmAmBmCmDDmDmDmAmCmBmDmCmAmmmDCCAmBmDmCAmDmBmCmmmmmmBBBCAmCmDmmmmmmAAABCBmCmDmmmmmmm"
noncomputable def fP208a : Tr × Tr := (tieT% scP 4 1 "CDmmm", tieT% scP 4 2 "m")
noncomputable def fP208b : Tr × Tr := (tieT% scP 4 3 "CDmmm", tieT% scP 4 4 "m")
noncomputable def fP208c : Tr × Tr := (tieT% scP 4 5 "DmAmm", tieT% scP 4 6 "m")
noncomputable def fP208d : Tr × Tr := (tieT% scP 4 7 "CmAmm", tieT% scP 4 8 "m")
theorem rP208 : zP208.run scP [] aP208 [fP208a, fP208b, fP208c, fP208d] = true := by decide +kernel
theorem sP208 : zP208.trans qP208 = true := by decide +kernel

noncomputable def aP209 : Tr := tieT% scP 4 0 "ABCAmBmCmAmBmCmDDmDmDmAmCmBmDmCmAmmmDCCAmBmDmCAmBmDmCmmmmmmBBBCAmCmDmmmmmmAAABCBmCmDmmmmmmm"
noncomputable def fP209a : Tr × Tr := (tieT% scP 4 1 "CDmmm", tieT% scP 4 2 "m")
noncomputable def fP209b : Tr × Tr := (tieT% scP 4 3 "CDmmm", tieT% scP 4 4 "m")
noncomputable def fP209c : Tr × Tr := (tieT% scP 4 5 "DmAmm", tieT% scP 4 6 "m")
noncomputable def fP209d : Tr × Tr := (tieT% scP 4 7 "CmAmm", tieT% scP 4 8 "m")
theorem rP209 : zP209.run scP [] aP209 [fP209a, fP209b, fP209c, fP209d] = true := by decide +kernel
theorem sP209 : zP209.trans qP209 = true := by decide +kernel

end AK
