import Cert.TC080

/-! # The search tree of box C08, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC080 : Tr := tieT% scC08 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC080a : Tr × Tr := (tieT% scC08 2 1 "m", tieT% scC08 2 2 "m")
noncomputable def fC080b : Tr × Tr := (tieT% scC08 2 3 "m", tieT% scC08 2 4 "m")
theorem rC080 : qC080.run scC08 [] aC080 [fC080a, fC080b] = true := by decide +kernel

noncomputable def aC081 : Tr := tieT% scC08 3 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC081a : Tr × Tr := (tieT% scC08 3 1 "m", tieT% scC08 3 2 "m")
noncomputable def fC081b : Tr × Tr := (tieT% scC08 3 3 "m", tieT% scC08 3 4 "m")
noncomputable def fC081c : Tr × Tr := (tieT% scC08 3 5 "AmBmBABABABAq0;Bmtmmmmmmmmm", tieT% scC08 3 6 "m")
theorem rC081 : qC081.run scC08 [qC080] aC081 [fC081a, fC081b, fC081c] = true := by decide +kernel

noncomputable def aC082 : Tr := tieT% scC08 3 0 "AmBAABmBmBmAAmBmAmmmmmBCAABCmCmCmABAmAmmmmmmmCACBABCCAAmAmBmmmAAmBmmABmmmCAmmmBCAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC082a : Tr × Tr := (tieT% scC08 3 1 "m", tieT% scC08 3 2 "BmBmm")
noncomputable def fC082b : Tr × Tr := (tieT% scC08 3 3 "m", tieT% scC08 3 4 "m")
noncomputable def fC082c : Tr × Tr := (tieT% scC08 3 5 "m", tieT% scC08 3 6 "m")
theorem rC082 : qC082.run scC08 [] aC082 [fC082a, fC082b, fC082c] = true := by decide +kernel

noncomputable def aC083 : Tr := tieT% scC08 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC083a : Tr × Tr := (tieT% scC08 2 1 "m", tieT% scC08 2 2 "m")
noncomputable def fC083b : Tr × Tr := (tieT% scC08 2 3 "m", tieT% scC08 2 4 "m")
theorem rC083 : qC083.run scC08 [] aC083 [fC083a, fC083b] = true := by decide +kernel

noncomputable def aC084 : Tr := tieT% scC08 3 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC084a : Tr × Tr := (tieT% scC08 3 1 "m", tieT% scC08 3 2 "m")
noncomputable def fC084b : Tr × Tr := (tieT% scC08 3 3 "m", tieT% scC08 3 4 "m")
noncomputable def fC084c : Tr × Tr := (tieT% scC08 3 5 "AmBmBABABABAq0;Bmtmmmmmmmmm", tieT% scC08 3 6 "m")
theorem rC084 : qC084.run scC08 [qC083] aC084 [fC084a, fC084b, fC084c] = true := by decide +kernel

noncomputable def aC085 : Tr := tieT% scC08 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmABAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmBCAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC085a : Tr × Tr := (tieT% scC08 3 1 "m", tieT% scC08 3 2 "BmBmm")
noncomputable def fC085b : Tr × Tr := (tieT% scC08 3 3 "m", tieT% scC08 3 4 "m")
noncomputable def fC085c : Tr × Tr := (tieT% scC08 3 5 "m", tieT% scC08 3 6 "m")
theorem rC085 : qC085.run scC08 [] aC085 [fC085a, fC085b, fC085c] = true := by decide +kernel

noncomputable def aC086 : Tr := tieT% scC08 3 0 "AmBAABmBmBmAAmmmmmBCAABCmCmCmABAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmBCAmmmmBmACmmmmmCmBmAmmmm"
noncomputable def fC086a : Tr × Tr := (tieT% scC08 3 1 "m", tieT% scC08 3 2 "BmBmm")
noncomputable def fC086b : Tr × Tr := (tieT% scC08 3 3 "m", tieT% scC08 3 4 "m")
noncomputable def fC086c : Tr × Tr := (tieT% scC08 3 5 "m", tieT% scC08 3 6 "m")
theorem rC086 : qC086.run scC08 [] aC086 [fC086a, fC086b, fC086c] = true := by decide +kernel

noncomputable def aC087 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC087a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC087 : qC087.run scC08 [] aC087 [fC087a] = true := by decide +kernel

noncomputable def aC088 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC088a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC088 : qC088.run scC08 [] aC088 [fC088a] = true := by decide +kernel

noncomputable def aC089 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC089a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC089 : qC089.run scC08 [] aC089 [fC089a] = true := by decide +kernel

noncomputable def aC0810 : Tr := tieT% scC08 1 0 "AmAAsAAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC0810a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0810 : qC0810.run scC08 [qC087, qC088, qC089] aC0810 [fC0810a] = true := by decide +kernel

noncomputable def aC0811 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0811a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0811 : qC0811.run scC08 [] aC0811 [fC0811a] = true := by decide +kernel

noncomputable def aC0812 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0812a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0812 : qC0812.run scC08 [] aC0812 [fC0812a] = true := by decide +kernel

noncomputable def aC0813 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0813a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0813 : qC0813.run scC08 [] aC0813 [fC0813a] = true := by decide +kernel

noncomputable def aC0814 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0814a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0814 : qC0814.run scC08 [] aC0814 [fC0814a] = true := by decide +kernel

noncomputable def aC0815 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0815a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0815 : qC0815.run scC08 [] aC0815 [fC0815a] = true := by decide +kernel

noncomputable def aC0816 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0816a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0816 : qC0816.run scC08 [] aC0816 [fC0816a] = true := by decide +kernel

noncomputable def aC0817 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0817a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0817 : qC0817.run scC08 [] aC0817 [fC0817a] = true := by decide +kernel

noncomputable def aC0818 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0818a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0818 : qC0818.run scC08 [] aC0818 [fC0818a] = true := by decide +kernel

noncomputable def aC0819 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0819a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0819 : qC0819.run scC08 [] aC0819 [fC0819a] = true := by decide +kernel

noncomputable def aC0820 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0820a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0820 : qC0820.run scC08 [] aC0820 [fC0820a] = true := by decide +kernel

noncomputable def aC0821 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0821a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0821 : qC0821.run scC08 [] aC0821 [fC0821a] = true := by decide +kernel

noncomputable def aC0822 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0822a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0822 : qC0822.run scC08 [] aC0822 [fC0822a] = true := by decide +kernel

noncomputable def aC0823 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0823a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0823 : qC0823.run scC08 [] aC0823 [fC0823a] = true := by decide +kernel

noncomputable def aC0824 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0824a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0824 : qC0824.run scC08 [] aC0824 [fC0824a] = true := by decide +kernel

noncomputable def aC0825 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0825a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0825 : qC0825.run scC08 [] aC0825 [fC0825a] = true := by decide +kernel

noncomputable def aC0826 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0826a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0826 : qC0826.run scC08 [] aC0826 [fC0826a] = true := by decide +kernel

noncomputable def aC0827 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0827a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0827 : qC0827.run scC08 [] aC0827 [fC0827a] = true := by decide +kernel

noncomputable def aC0828 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0828a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0828 : qC0828.run scC08 [] aC0828 [fC0828a] = true := by decide +kernel

noncomputable def aC0829 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0829a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0829 : qC0829.run scC08 [] aC0829 [fC0829a] = true := by decide +kernel

noncomputable def aC0830 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0830a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0830 : qC0830.run scC08 [] aC0830 [fC0830a] = true := by decide +kernel

noncomputable def aC0831 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0831a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0831 : qC0831.run scC08 [] aC0831 [fC0831a] = true := by decide +kernel

noncomputable def aC0832 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0832a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0832 : qC0832.run scC08 [] aC0832 [fC0832a] = true := by decide +kernel

noncomputable def aC0833 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0833a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0833 : qC0833.run scC08 [] aC0833 [fC0833a] = true := by decide +kernel

noncomputable def aC0834 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0834a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0834 : qC0834.run scC08 [] aC0834 [fC0834a] = true := by decide +kernel

noncomputable def aC0835 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0835a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0835 : qC0835.run scC08 [] aC0835 [fC0835a] = true := by decide +kernel

noncomputable def aC0836 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0836a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0836 : qC0836.run scC08 [] aC0836 [fC0836a] = true := by decide +kernel

noncomputable def aC0837 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0837a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0837 : qC0837.run scC08 [] aC0837 [fC0837a] = true := by decide +kernel

noncomputable def aC0838 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0838a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0838 : qC0838.run scC08 [] aC0838 [fC0838a] = true := by decide +kernel

noncomputable def aC0839 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0839a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0839 : qC0839.run scC08 [] aC0839 [fC0839a] = true := by decide +kernel

noncomputable def aC0840 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0840a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0840 : qC0840.run scC08 [] aC0840 [fC0840a] = true := by decide +kernel

noncomputable def aC0841 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0841a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0841 : qC0841.run scC08 [] aC0841 [fC0841a] = true := by decide +kernel

noncomputable def aC0842 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0842a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0842 : qC0842.run scC08 [] aC0842 [fC0842a] = true := by decide +kernel

noncomputable def aC0843 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0843a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0843 : qC0843.run scC08 [] aC0843 [fC0843a] = true := by decide +kernel

noncomputable def aC0844 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0844a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0844 : qC0844.run scC08 [] aC0844 [fC0844a] = true := by decide +kernel

noncomputable def aC0845 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0845a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0845 : qC0845.run scC08 [] aC0845 [fC0845a] = true := by decide +kernel

noncomputable def aC0846 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0846a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0846 : qC0846.run scC08 [] aC0846 [fC0846a] = true := by decide +kernel

noncomputable def aC0847 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0847a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0847 : qC0847.run scC08 [] aC0847 [fC0847a] = true := by decide +kernel

noncomputable def aC0848 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0848a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0848 : qC0848.run scC08 [] aC0848 [fC0848a] = true := by decide +kernel

noncomputable def aC0849 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0849a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0849 : qC0849.run scC08 [] aC0849 [fC0849a] = true := by decide +kernel

noncomputable def aC0850 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0850a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0850 : qC0850.run scC08 [] aC0850 [fC0850a] = true := by decide +kernel

noncomputable def aC0851 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0851a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0851 : qC0851.run scC08 [] aC0851 [fC0851a] = true := by decide +kernel

noncomputable def aC0852 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0852a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0852 : qC0852.run scC08 [] aC0852 [fC0852a] = true := by decide +kernel

noncomputable def aC0853 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0853a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0853 : qC0853.run scC08 [] aC0853 [fC0853a] = true := by decide +kernel

noncomputable def aC0854 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0854a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0854 : qC0854.run scC08 [] aC0854 [fC0854a] = true := by decide +kernel

noncomputable def aC0855 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0855a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0855 : qC0855.run scC08 [] aC0855 [fC0855a] = true := by decide +kernel

noncomputable def aC0856 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0856a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0856 : qC0856.run scC08 [] aC0856 [fC0856a] = true := by decide +kernel

noncomputable def aC0857 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0857a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0857 : qC0857.run scC08 [] aC0857 [fC0857a] = true := by decide +kernel

noncomputable def aC0858 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0858a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0858 : qC0858.run scC08 [] aC0858 [fC0858a] = true := by decide +kernel

noncomputable def aC0859 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0859a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0859 : qC0859.run scC08 [] aC0859 [fC0859a] = true := by decide +kernel

noncomputable def aC0860 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0860a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0860 : qC0860.run scC08 [] aC0860 [fC0860a] = true := by decide +kernel

noncomputable def aC0861 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0861a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0861 : qC0861.run scC08 [] aC0861 [fC0861a] = true := by decide +kernel

noncomputable def aC0862 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0862a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0862 : qC0862.run scC08 [] aC0862 [fC0862a] = true := by decide +kernel

noncomputable def aC0863 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0863a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0863 : qC0863.run scC08 [] aC0863 [fC0863a] = true := by decide +kernel

noncomputable def aC0864 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0864a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0864 : qC0864.run scC08 [] aC0864 [fC0864a] = true := by decide +kernel

noncomputable def aC0865 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0865a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0865 : qC0865.run scC08 [] aC0865 [fC0865a] = true := by decide +kernel

noncomputable def aC0866 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0866a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0866 : qC0866.run scC08 [] aC0866 [fC0866a] = true := by decide +kernel

noncomputable def aC0867 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0867a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0867 : qC0867.run scC08 [] aC0867 [fC0867a] = true := by decide +kernel

noncomputable def aC0868 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0868a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0868 : qC0868.run scC08 [] aC0868 [fC0868a] = true := by decide +kernel

noncomputable def aC0869 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0869a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0869 : qC0869.run scC08 [] aC0869 [fC0869a] = true := by decide +kernel

noncomputable def aC0870 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0870a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0870 : qC0870.run scC08 [] aC0870 [fC0870a] = true := by decide +kernel

noncomputable def aC0871 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0871a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0871 : qC0871.run scC08 [] aC0871 [fC0871a] = true := by decide +kernel

noncomputable def aC0872 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0872a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0872 : qC0872.run scC08 [] aC0872 [fC0872a] = true := by decide +kernel

noncomputable def aC0873 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0873a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0873 : qC0873.run scC08 [] aC0873 [fC0873a] = true := by decide +kernel

noncomputable def aC0874 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0874a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0874 : qC0874.run scC08 [] aC0874 [fC0874a] = true := by decide +kernel

noncomputable def aC0875 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0875a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0875 : qC0875.run scC08 [] aC0875 [fC0875a] = true := by decide +kernel

noncomputable def aC0876 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0876a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0876 : qC0876.run scC08 [] aC0876 [fC0876a] = true := by decide +kernel

noncomputable def aC0877 : Tr := tieT% scC08 1 0 "Amm"
noncomputable def fC0877a : Tr × Tr := (tieT% scC08 1 1 "m", tieT% scC08 1 2 "m")
theorem rC0877 : qC0877.run scC08 [] aC0877 [fC0877a] = true := by decide +kernel

noncomputable def aC0878 : Tr := tieT% scC08 3 0 "AmCAACmCmCmAAmCmAmmmmmCBAACBmBmBmACAmAmmmmmmmBABCABCBAAmAmCmmmAAmCmmACmmmCAmmmBCAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC0878a : Tr × Tr := (tieT% scC08 3 1 "m", tieT% scC08 3 2 "BmBmm")
noncomputable def fC0878b : Tr × Tr := (tieT% scC08 3 3 "m", tieT% scC08 3 4 "m")
noncomputable def fC0878c : Tr × Tr := (tieT% scC08 3 5 "m", tieT% scC08 3 6 "m")
theorem rC0878 : qC0878.run scC08 [] aC0878 [fC0878a, fC0878b, fC0878c] = true := by decide +kernel

noncomputable def tC080 : Tr := srch% scC08 nC080 "t2t2m1m0mt2m1m0mt2m1m0mt2m1m0ummmummm2m1m0mummmmmm1t1m20mt20mt12mt2m1m0mummmm02t1m0m2mummmmt210mummm0ummmummm10ummmummm0ummmummm0m21mummm1ummmummm2t12ummmummmummm1m02mummm2ummmummmummm0m2t1m0m2mummmmt21m0ummmummm1ummm0ummmummm0m2ummmummm1m0t21m0mt0m21mummm1ummmummmm10mt0m21mummm1ummmummmm0t2m1m0mummmmt120mummm0ummmummm20ummmummmummm21m0mummm10mummm0ummmummm2m1m0mt2m1m0mummmmtummm21m0t21m0mummm10mummm0ummmummm2m1m0mummmtummm21m0ummmummm1ummm0ummmummm1t21m0mummm1m0ummmummm2m1m0mummmummm2m1m0mt21m0mt21m0mummm1m0ummmummm2m1m0mummm1m0t2m1m0mummmmt21ummm0ummmummm1ummmummm20mummm1m0ummmummm2m1m0mt2m1m0mummmm00mt21m0m2mmmmt12t21m0mt0m2ummmummmm1m0mtm21m0mummmm2m1m0m2mmm2ummm020mt1m20mt1mummm1ummmummmm1tm21m0mummmmt210mummm0ummmummm1m0mummm210mummm0ummmummm1m0mummmmt2ummm1m020mt1mummm1ummmummmmt2ummm1m0ummmummmummm2ummm1tm21m0mummmm0t210mummm0ummmummm1m0mummm210mummm0ummmummm1m0mummmummm21m0t1m2m0mt0m21mummm1ummmummmmmt12t1m0m2mummmmt20mummm1m0ummmummm0m2ummmummmummm1m02m0mt21mummm1ummmummm2m1mummm2t12mummm02ummmummm2ummmummm0m2ummmummmtummm21m0ummmummm1ummm0ummmummm1t2m1mmm0t210m0mt21mummmmm0tmmt210mummm0ummmummm0m1ummmummm21m0mummm10mummm0ummmummm1m0mtm21m0mummmm0m21mt2m1m0mummmm1tmm20mt1mummmmmummm2m1m0mt0m2t1m0m2mt21m0mummm1m0ummmummm2m1m0mummmmt21m0t2m1m0mummmmt21ummm0ummmummm1ummmummm20mummm1m0ummmummm1t2m0mummmm0t20m1ummmummm10mummm0ummmummm2m1m0mummmummm0m2t2m1m0mummmmt20mummm1m0ummmummm0m2ummmummmmumtt0mt0m0mt3tmtmm12tmt3mmmm0tmtmmm3m1m0mt3m1mmtt2mmmmmmmm2m1m0tt0m2m12m1m0mt2m1m0mt0m21mummm1ummmummmmm20mt0m2m1mt0m2m1ummmummmmm10mt20t1m2m1m0mummmm1t0m21mummm1ummmummmmt210mummm0ummmummm10ummmummmummm21m0mummm10mummm0ummmummm0t12m0m1mummm20m1ummmummm10mummm0mummmm1t201mummm1ummmummm01ummmummmummm20m1mummm01mummm1ummmummmummmt0m21m2m1m0mummm12m0m1mummm20m1ummmummm10mummm0mummmm0mtummmt20m20mummm10mummm0mummm10mummmummmmmmtummm2m1t2m1m0mt0m2t2m1m0mummmmt20mummm1m0ummmummm2m1m0mummmmm0t20mt0m2m1t2m0m1mummmmt20mummm10mummm0ummmummm2m1m0mummmm10mt201mt2m1m0mummmm1t20m1ummmummm01mummm1ummmummm2m0m1mummmt210ummmummm0ummmummmummm210mummm0ummmummm10ummmummm0ummmummm01t2m0m1mummmmt210mummm0ummmummm10ummmummm0ummmummm0m21mummm1ummmummmummm0m21mt0m21mummm1ummmummmm1t0m21mummm1ummmummmmt210mummm0ummmummm10ummmummm0ummmummm0m21mummm1ummmummm0tt2m10m21m0mummm10mummm0mummm0m20mummm10mummm0mummmmmtummm20mt20mummm10ummmummm0ummmummm0m2m1ummmummm10t21m0mummm10mummm0mummmmtummm210mummm0ummmummm10ummmummmummmummmt0m2m12m0m1mt2m1m0mummmm20mt2m1m0mummmm10mt20m1ummmummm10mummm0mummm2m1m0mummm0mt20mummmummm20mummm10mummm0mummmmummm"
theorem cC080 : scC08.run [] [] tC080 nC080 = true := by decide +kernel

noncomputable def tC081 : Tr := srch% scC08 nC081 "utttttmt12tm2t1mm2t1mm1tmt21m0mmmm0tm0mmm1m0tm1mmmtm1m01mmmmtm2mmt12t12t0ttt12tt1m0mm1mm2mmm20mmmmmmmt1mt0m2mmm1mm21m0tmmmm00tt1mmmmt2mmmm2tt1mmmm1m0m2tmmm21m0tmmmm120t2tmmmmtm2mm0tmmm0ttmmmmt12t2m1mm2mm21mmmm12mmmttt2m1mm12mmm12mmmt121mmmm122mtm1mm2mm0mmttt12t121mmmm12t1mm2m0mtmmtm02mmm0mm12mm0mtmm20mm1m0mm121t22tmmt1m0m1mm1m0m2mt1mm1m0m2m1mm1m20tmmtm21m0tmmm0mmm21m0mt2mt1m0mm1m0mm2mm21m0mtmm1m0mm02ttm0mtm2mm0mt20mmmt2mmmttmm1mtmmt2tm02tm0mmmmtm1mm2t02t20mm1tmmtm0m2mm0mt2t2mmm1mmt2mmm121mmmmtm2mm01t20mmm2mmmt2m1mmt2mmm11tmmmm21tm21mmmt0mm0m0mmtm1mmt02mm2mm202mmm1m0mmt12t1m0m2t0mmm1t0tmm2tmmmt0mmmt0m12mmm0tmm1mmt1m0m2m1m0mm2m1mm21mt0m21tmt2mmmmmt0m1m20m0mmmm1m0mm12t0m0m2mmtmm0mtmtmmt0mmtmm121t2mm2mm0mm1m20mmm0tm2mm2mmt12t12tm2tmtmmm2mm0mm1t22m1m0mm1mmm0tmmtm2mmt21mtmmtm1mm1tmm20mmmt012mmm2mm0t2mmm2mm1t2t2m1m0mm1mmt21m0mm1m0mm1mm21mm1m2mmtt0m1mm2mm02mmmttt21t2mm2mmtm0mm1t12mm2m0mm1m20mm0mmt01mm1mm120mmmm2t01mmm1mm1tt1m0mm1mm1mmtt12mmm1mm0mmt121tmm0mm1m0tmmm20mm1mm12tt1mm1mm1mmt1m0mm1mmt2m0mm2mmtt21m0mm1t2mm2mmt1mm1mm121mm21mmm2mm12t1mmt1mm1mmt2tmm0mmt2mmmtt1mm2mmt0mmmttt12t1mm2mmt1mm1mmt2mm2mm12t1mm1mmt2mm2mmt2mmmt12t1mm2mmt1mm1mmtmm12t1mmttmmmtmmtmmmttttmtt22mmm121mmmmt121t2mmmtm0mmt20mm0m1mm21m0mm1m0mt1m0mmm2m10mmmt12t0mmmm2mm12mmmttt12tmmmm121mm1m2mmtmmt122m0mm21m0mmm12mmm121mmmmt12t2mm2m0mmt1mm21mmmt2mm2mm12t1m0mm2m1mmt2t1mmm1mm1m2mmt10mmm2m1mmttt12t1mmt1mm1mmt1m0mm20mm1mmt2m10mmm2mt1mmm12ttt1mmmmmttt1mmmmmttt12mmmmmm12t1mm1mmt1mmt1mm1mmttmmtm2mmtt121mmt1mmm0mm21mm1mm12t1mmt2mmmt2mmtmmt2mmtmmttt12tmmtmmtmm2tmm1tmmmt2tmm1mm12tmmmmmtutttttm1mmt12t1tm21mmm2tm0m1mmm1t21tm2t1mmmm0mmm21mt0m21tmm0t20mmmmmmtt0m21mmm0mmm1m0mm2t01tm20m12tm0m12tmtmmmt20mmmt20mmmmmt20mmm20m12t0mmt0m12mmmm0mm0mm0m1m2mmmtm20mtm0m2m1mm0mtm120mmm0m2mm1tm201tm201m2tm01m0mmmmmm0t2mm2201mmm1tm0mmtm0mm1mtm2mmtm2mmmm0tm120tm2mmmmmmummmt0mm10mm0m20t1mtm2tmmmmmmtm1m20mmmt20mmm2t02tm2mm1mm2tm02mmmm0tmm2t020tmmm1mm2mm0m2tm0mmm10tmmm0t2mmmtm2mm10tmmm0t1mmm2tmtm2mmmt1t2tt12mm2t0mm0mmm1m2mm1m0mmm21mmmtt2tt0mmmm1mt0mmm2mmm12mmtmmtt121mtmmmtmm121mm1tmmm2mm1t21mtmm1mm21tm20mmmtm2mm1mtmmtt2mmm2m1mmtt12t1t21m0mm1m0m2mm21m0mm1m0mmt210mmmm0tt2mmmm2m12mmmt12tt1m0mmmmttmmm20m1mm0m12mmm12mmm1t2tm1mmmtt2t1mmmmmmt2tmmmt2m0mmmt2m1tm0mmtmmt2m10mmm2mm12t12tmmtmm20mmm12tm1mm1mm20mtmmtmmt1mtmm12mm20mmmt2m1mm20mtmm1m0mmt1t21tt21mmmmm20mt120mmmmtt12mmmmm0m1mm1t2mmm2mm21mm1mmt20mtmm10mm0m2m1mm2m1mm121t2mm2tmmmt2mm20mmm1t2mmtmmt2mm2mm2tm0mm1tmmtmmtt1t212t1mmtmmtmmt20mmm20mm0mm1tm2mmtmm21t2mmmt2mmm1tmm2tmmmt2tmm1tmmtmm2tmm1tmmtmm12t12mmtm2mm12mmtmmt1mtmm1mtmmt12mmm2m1mmt12t1tmm2mm1m2mmt1mm1mmt2m1mm2m1mm121tmmt2mmmt1mm1mmt2m1mm2m1mmtttmt1tm21mm1mmtm2tm0m2mmmt1t21mtmmm2mmttt2mmm2mmm121mmmt2mmmtt1t2m1mmt21mm1mm2mmt2m1m0mmt2m1mmm121tmmtmm1mm2m1mmt12t1mm1mmt1mm1mmt2m1mm12mmm121tmmtmmt12mmm1m2mm2tmm1tmmmtt1t21tmmtmm1mm21mm1mtmmt1mm2mm12t1mm1mtmmt1mm1mmt2m1mm2m1mmt12t1mm1mmt1mm1mmt2mm1mm12t1mm1mm1mm2mtmmtttttttu1mz1zzu1mz1zzu1mz1zzu1mztz1mzutz1mz1zztz0zz01mzz0mt1mz1m0mzt01mm1mm0mm0tt0mmm1m0mmtm1m0mmtt01t01mmm010t10tmtttmmmmmmtt10m10mmmmmm1tmtmmm0mm1tmttmmmmm1tmt1mmtt0mmmm01mmttmmtmtmm0101mmm0mm01mmm01t01tmm0tmmmm0t1mm1t0mmmm1mm0tt1mm1m0mmt101mmm0m1mm1mmt1m0mmt1mmmt1mm1tmm0mmtt0t101tmm0mm1mtmm01mmtmm10t101mmm0mm101mm1mm0mmt1mm10mmm01tmmm10mmmt1tmm0tm0mm1mm1tmm0m1m0mtmm010t01mmm10tmmmmt1mm1mm0t1mm1mmt1mmmt1mm1m0mm0t1t0t10mm0mmmtmm01mm0mm0t1mm1mmtmm10t1mmtmmtmt1mmm01tmmmtmtmmtt1m0tmmm1m0mm01tmmtmmtmmtt0t10tmmtmm0mm10mm0mmt1tmm0mm1mm0t10tmmm0mm101mmm0mmt1m0mm1m0mm0t1t0mm0mmt0mm0mm10tmmtmm0mmtt1m0mm1mm1m0mmtt0t10tmmtmm0tmmmt10mm0mmmt1m0mmt1mmmmtmm"
theorem cC081 : scC08.run [] [] tC081 nC081 = true := by decide +kernel

noncomputable def tC082 : Tr := srch% scC08 nC082 "stttmt2tm301mmm12tmmmm0mm0123t0tmmmtt2m0mmm2mmt0tt2mmmmmtt2m1m0mm0mmm1ttmmmtmt3m0mmm3mtmtmm3tm2mmt0mm02m1mmtm3m0mmtt023t2mmmm1t2mmm3mm3m0ttt2m1mm2mmmmt3ttm2mmt2mmm02tmtmm1mtmt3mmmttm3m0mm0t3m2mm33m2m1mtmm2m1mtmt3mmmtm3mtm02mmmt3m0mt3m0m0t31ttmmm0mtmtmm232m1mmm131mmm3mmmt3m0mmt3tmm2tmm0tmmmt3m0mmmmm023m2mm1mmtmm0123t0mm2m0mmt0mm0mmt0mm0mmtm0mmtmmtt023t02m1mmm023mm1mmmt02mmm02m1mmm10t23mmm3mmtmmt0mm03mm2mmt3mm3m0mm0230t2mm2mmtmmt02mmm02mmm130tmmtmm0mtmm30mtmm20mm0m1mm3m0tm2mmm02t30t2mm2mmm0t2m1mmmtmm3012mmmmt0m2mm02mmtmm1t0t3mm3mm3mm03m2mm3m2mmt30mmtm0mm30mm0m2mmtt30mm02mmm3m02mmmt3m2m0mm3m02m1mmmttttm1mmt2m1m0mtm2mm23tmttmmmtmtmm1t1mmt1m0m3m2mmm0mt3m2m1m0m1mm32m1mm2m10mm0mt2m1mm3m2m1m0m3m2mmt2tt3mm3mm3m2mm1ttmm3mmt0mt3ttt1mmmmm2ttmmm1tt1mt0mmmmm0ttmmmt32mm2m11mm0mt2m1mm23mm1m0m2mm3t2m1m0mtm3m2mmm2t32m1mmmm1t0m3mmm0t3mmmt3t3m2mm3m2m1mm2m1m0mt3m2m1m0m3mm3tm3m2mm1m0m3m2m1mm33tmm2m1m0mt2mmt3m2m1m0m3mmm231m0mtmt2mmmm130mm1m0mm00m3tmt3mmm2m1mm3t3mt2m1mm2m1m0m2mm3t2m1mmt3m2m1m0m3m2mm3m2m1m0m3tmm2m1m0mtm2m1mm2tm32m1mtm0m32mmmm01mtm0m3tm3m2mm2mtm1mmtt3m2m1mm33m2mm2m1m0m3m2m1mmt33m2m1m0mtm3m2mm232mmm1m03mmt3m2m1m0m0mm33m2m1mm2m1m0m3smmm2m1m0msmmm3t33m2mm2m1m0m3m2m1m0msmmm33smmm2m1m0msmmm232mmm1m03m2mm3smmm2smmm1m0smmmsmmm232m1m0mt32mmm32m1m0msmmm2mm2mm131m0mtm31m0msmmmmm030mt3mm30msmmm20msmmm0m1msmmm20mtm32mmm0m1mtm3mm3t3smmm2m1m0msmmm3smmm2smmm1smmm0smmmsmmm2t32m1m0msmmmm32smmm1m0smmmsmmm2m1m0msmmm1tm31m0msmmmm0t0m3smmm2m1mm30smmmsmmm20msmmm10msmmm0msmmmsmmm2ttm32mmm2m31m0mt32mmm2m31m0tm32mmmt30mtm32mmmm32tm32mmm1m0tm30m2m1msmmmmt32m1m0smmmsmmm0msmmm32smmm1smmm0smmmsmmm2m1m0smmmsmmm2m1m0mtm32m1m0msmmmm1m0mtm32mmm1mm01tm31m0mtmtm31m0m31m0mt31m0msmmmm31m0smmmsmmm21m0msmmmmmmmt3mtm2mm30mt3m2mm30tm3mmt0m3tm3m2mm2m1mm30tm0m3smmm2mmt30smmmsmmm20msmmm1m0msmmm30smmmsmmm02smmm1msmmm2smmm1smmmsmmm20mt32mmm302mm2smmm1msmmm2mm1tm0m31m0msmmmm0mt3m2mm30msmmm20msmmm0m1msmmmt0m2m1mm20m30m2m1mtm32mmmm1m0m0m3tm3m2mm2mm02mm2tmtm32mmm1mtmtm3m2mmt12t3tm3m2mmm3t2m1mm3m2m0m3m2mmtm32mmmmt0mm03mmt3mm3tm3mm2m1mmst0mt0mtmmmmmm3m1mt0m3m2m0mts0mtttmmmmmmtt2m0mmmmt0m3m1mm0mm0mt3m2mtmmm2t32m1mm2m1mmt32m1mm0mm32mmm1t2mmt1m3mm2mm0t0mmt3mmm3mtm2m1mmtt023t1mm2m1mmt2mm2mm1t3m2mm1m0mmtm3mmt3m2mmt3m2mm3mm232m1mtmtmmt2m1mmtt2m1mmmm1231mm0mm1mm03m2mm3mt2mmm2t32m1mm0tmmm32m1m0mm2m1m0mm1t31mm0tmmm31m0mm21m0mm1mm0t13mmm3m0mmt3mmt3m2mm3m2mmtttttttt11mm0q0;q1;11mm00m1mm1m0m2m1mm12mm0m1m0mm12mm01mm2m1mm1m0mm1mmt1mm12mm0mmtt12m1mm0mm12mmm12t1mmtmm1mm02mmtmmtt12tmm1mm0t1mm2mmm12tm1mm1mm02mm1mm1t21mm1mm21mm1mm0t2mm2mmtmtmm"
theorem cC082 : scC08.run [] [qC081, qC082] tC082 nC082 = true := by decide +kernel

noncomputable def tC083 : Tr := srch% scC08 nC083 "ststttttmt2mm1mmt2t1mmm1tmm0mtmm12t32mm1mm3mmtmm0tmmmtt1232m0mm2mmm0tm3mmtmm12132mmm3mm31mmm02m0mmtm3mm1t231m0mm2m1m0mm31m0mtmm1m0mm2312mmm2m1mm13mm3mm0t30mm2m0mm0mmt3m1mm3tmm122mmtmm0tmmtm3mmtt1231t2mm2mmt0mm0mm1t2mm2mmt0mm0mmt31mm1m0mm31m0mm1m0mmt0013mmm3mm2m1m0m2mm003m1mm3m2mmt2m0mm3m1mm12t132mm23mmm30mm0mtmm312mm0mm123mmm0mmt31m0mmt1m0mm1mm31m0mm1m0mm0t02mm3m12mmm3m10mmm3tmtm3mm01tm2mmmmt12312mm0mtmm2m1m0mtmm13mm03mm3m2mm030mm120mtmm0mm0mm23tmmtmm1tmm0mtmt2mmm12312tmmtmm0tmmtmm12tmmtmm0mm13m2mm30mm0mm003m1mm3m2mm3tm0mm012t3mm31mmmtm3mmtm3mmt3mm2mmtt012t312tmmm0mm12mm0mtmm312t3mmmtmm0tmmtmm012tmmmmmt13mm03mm3m2mm31m0mm1tmm0m2mmt30mm01mm1mm30mm01mm12mmmt03m1mmt3m1mm2m1mmt2mtt1m0m3m1mmm0mm3m12mmm12t312mm0mtmm12mm0mtmm32m1m0mm12mm0mmt31m0mm1m0m2mm13mm03mm3mm0t03m1mm13m2mmm30mm10mmmt3tmm12tmmtmm0mm3tmm12tmmm0mt3mmmt12t312mm0mm12mm0mm312mm0mm12mm0mmt13mm03mm23mmm13mm30mm0mm0t30mm10mmm03m1mm3m1mmt3tmm2m1m0mm3m12mm0mm123t12mm0mm12mm0mmt12mm0mm12mm0mm31mt0mm0mm1tmmt0mm0mm0t03m1mm3m1mm30mm10mmm3tmm0t2m1mm1mmtmmttttmt12t1mm31mm22mm1mm13mmm0mtm3mm1t22m31mm0mm1m0mm23t2mm2mmm23mmm0tmmt3m2m1m0mm32mm12tmtmm3mm0tmtmmt3m1mm30mm2m0mt1mm2m1mmtt12t32mmm3mmm0tmmt3m2m1m0m3mt1tt2mmmm0ttttmmmmmt3tm2m0mm2tmm01mtm3mmtm3m1mm3tttt3m1mmmmmm2m0tttt1m3mmmmmm3ttm3m1mmtt3m2m0mmmmt123mmm0mm2tt32m1mmmmm0tt130mmm3m0mmmm3tmtmmt1mm2tmm1mmtt1m0mt3m1mt0m1m0m3m1m0mmmmmm3m1mm123m1mm3mm0mm12t31mm1mm31mm1mmt3mm13mm3mm0tm0mmtm3mmtt12t323mm01mmm12mmm31m0mm1m0mmt13mm3m2mm03mm3mm0t2mm30mm10mmmt3mm3m1mm2t31m0mmt2m0mm1mm312mmm12mm0mm1tt31mm0mm1m3mm31mm1m0mm0t02mm3m1mm20mm1mm3tm2mm1tmmmt12312mmtm0mm1m0mtm3mm13mm03mmt3mm3mm003mm3m1tmmm3m12tmmm0mtmm12312mm0mm12tmmm0mm31m0mm1m0mm03m10mmm123mtm1mmm0tm2mmtmtmmtt12t312mm0mm12mm0mtmm312tmmm0mm1tmm0mmt13mm30mm20mmm13mm30mm0mm0t30mm10mmm30mm10mmmt2m0mt3m1mm2mmt3mt0mt0mmm1mm3m1mm12t32m1m0mtmm12mm0mm312mm0mm1m0mmt13mm30mm0m2mm1m3m0mm0t03mm3m1mm13m0mmmt3tmm12tmmm0mmt3m1m0mm3m1m0mmt123t12mm0mm1m0mmt1m0mm1m0mmt13mm3m0mm31mm1m0mm0t23mmm3m10mmmt3m1m0mm3m1mm123t1m0mm1m0mmt1m0mm1m0mmt13mm3m0mm13mm3m2mm0t3m12mmm13m0mmm3m1tmmtmmtttt01ttmmmmm01tm2mmmmt12tm1mmt01mmm0mm0tm2mmt1mm2mm01t21mm0mmt2t0mmm0mm2mmtmmt2m0mmt2mmmt0t12tm0mm01mmm0m2mm12t01mmm0mm01tmmmm02mm2mmt2mmt2mm2mm01t20tmmm1mm201mmm1mmt02mmm2mmt0mm1mmtt01t201mmm01mmm201mmm0mmt2mm2mmt2mm0mm012t0mm0mmt0mm0mmt0mm0mmt2mm0mmt012t0mm0mmt0mm0mmt2mm2mmt1mm0mm01201mmm0tmmm02mm2mm2m0mmtt01t201tmmmm01mmtmm20mm0mmt02mm2m1mm20mm0m1mmtt12mm0mm12mm0mm12tmmtmm0mtmm0tt120mm0mm0m2mmmmt2m01mmtmm2m1m0mmt0mt2m0mm1m0mm0mmttp0;tt01t2t1m0mm01mmm1mt0mtmm0mm21m0mm1m0mmt02mmt2m1mm2mm20mm10mmmt2tmm12mtmm0tmmtmm1t2mmm0tmmt2mm2m1mm12t1m0mm1m0mmt0mm0mm0t120mmmm20mm0mmt1m0m1m0mm2m1m0mmt12t1m0mm1m0mm1mtmm0t2m1mm2m1mmt2m1m0mm01mmm0121m0mm1m0mm20mm0mmt1m0mm2m1mmtt1t21m0mm1m0mm21m0mm1m0mm0t20mm1mm20mm1mmt12mm0mm2m1m0mm1tt21mm1mmmm0tt2mmmmt2m0mm2m1mmt1m0mt2m1mm2m1mm1mmttttttmtm0mmttt00m1mmm0mm00m1tmmmm0t1m0tmmm1mmtmmtt01tmm0mmt1m0mtm1mmm01mmm0t10tmmtmm01mmm101mmm0mmt1m0mm0mmtt01t01tm01mmmmmt0t1mmmmmtmmt1mmtmm010tmmtmmtm0mmt1mm1mm0t10tmmm0tmmm10tmmtmmt0mmmt1mmt1mm1mmtt0t10mm0mm10mm0mmttmm1mm01t0mm0mmtmmt1mmmt01tmm0mmtmmt01mmmmttmmm"
theorem cC083 : scC08.run [nC082] [] tC083 nC083 = true := by decide +kernel

noncomputable def tC084 : Tr := srch% scC08 nC084 "rtttmttm12mmmt1212mmmm0mm22ttmmm1tmm0tmmm1t1mm21mtmtmm1m0mtmtmm010tmmm0mmtm012mmmmtt1t2mt1mmm2tmm1mm0tmmt1t22mm1tmmmm0t2mmmt0tm12ttm1mm2m1m0mtm2mtm1mmmmtmtm2mm12t2m0mtt2m1m0mt1mm2m1m0m2mmmmmt21m0mttmtm1m0m22mmmt2mmmmt2mmmrmt0mt0tmmt0mtm1mm0ttt1m2mmmmmt3tm3m2m1m0mm012tm0mmtm31mmmtm2mmtm3mm3m2m0mt3tmtmm2tmt32mmmm1m0tmtmmmt3m2m0m3mmmmmmtt1m0m1m0mt2m1m0mt12t2m1m0mt2m1m0mt2m1m0rmmmrmmmmmmt21m0t21m0mt2m1m0mrmmmm10mt21m0mrmmm10mrmmm0rmmmrmmm2m1m0mrmmm0t21m0mrmmm10mrmmm0rmmmrmmm2m1m0mrmmmt210rmmmrmmm0rmmmrmmmrmmm21m0mrmmm10rmmmrmmm0rmmmrmmm2m1m0mt2m1m0mrmmmmt21t0m2mrmmmm0t210mrmmm0rmmmrmmm10rmmmrmmm0rmmmrmmm2m10mrmmm0rmmmrmmmtrmmm21m0rmmmrmmm1rmmmrmmmrmmm21m0mt21m0mrmmm1m0rmmmrmmm2m1m0mrmmm1t2m1m0mrmmmm0t210mrmmm0rmmmrmmm10rmmmrmmm0rmmmrmmm2m10mrmmm0rmmmrmmmtrmmm21m0rmmmrmmm1rmmmrmmmrmmm21m0mt2m1m0mt21m0mrmmm1m0rmmmrmmm2m1m0mrmmmm1tt2m1m0m2m1m0mrmmmmm0tt21m0m2m10mrmmm0mrmmm10m21m0mrmmm10mrmmm0mrmmm0mrmmmmmt21t2m1m0rmmmrmmmm0t210mrmmm0rmmmrmmm10rmmmrmmmrmmm21m0mrmmm10mrmmm0rmmmrmmmrmmmrmmm21m0t2m1m0mrmmmmt21m0mrmmm1rmmm0rmmmrmmm2m1m0mrmmm1t2m1m0rmmmrmmmm0t210mrmmm0rmmmrmmm10rmmmrmmmrmmm21m0mrmmm10mrmmm0mrmmmrmmmrmmm2m1t2m1m0mt2m1m0mt21m0mrmmm1rmmm0rmmmrmmm2m1m0rmmmrmmmmm0t20mt2m1m0mt2m1m0mrmmmmm10mt210mt2m10mrmmm0rmmmrmmmm0mt210mrmmm0rmmmrmmm10rmmmrmmmrmmm21m0mrmmm10mrmmm0rmmmrmmm10mtrmmm210mrmmm0rmmmrmmm10rmmmrmmmrmmmrmmmt0m21m2m1m0mrmmm12m10mrmmm0mrmmm210mrmmm0mrmmm10mrmmm0mrmmmm0mrmmmmtrmmm2m1t21m0mt2m1m0rmmmrmmmm1t2m1m0mrmmmm0t210mrmmm0mrmmm10mrmmm0mrmmm2m10mrmmm0mrmmmtrmmm21m0rmmmrmmm1rmmmrmmm2m1m0mt21m0mrmmm1m0rmmmrmmm2m1m0mrmmmrmmmt1m0m2m1m0mt2m1m0mt2m1t21m0rmmmrmmm1rmmm0rmmmrmmm2m1m0rmmmrmmmrmmm2m1m0t2m10mrmmm0mrmmmmt2rmmmrmmm2m1rmmm0rmmmrmmmt2m1m0m2m1m0mt2m1m0mrmmmmmmmm2t1mm2mtm0mm1t12mm0mm20mm0mm0tm12mmm1mmt2tttttt2mmmmmmm1mm1ttttttt1m0mmmmmmmmm0ttttmmmmmt121mmm0mm2tmm0tmmmtt21mmttt01mm2m1m0mm1m0mm1m0mm1m0mm121mm1mm0mm121mm1m0mm00mmmttt2t1mm2mm1t21mm1mm1m2mm0t1mm1mmt1mm1mm2t1mm0mm1t21mm1mm1m2mm0t1mm10mmmt1m0mm2m1mmt1t2t1mmmt21mmmm2mm0tt1mmmm2tmmt1m0m1mm1m0m2mm121mm1mm0m2m1tmm0mt1mm2mmt12t1mm1mmttmm1mm0t1mm1mmtm1mm12t1mm1mmt1mmm0t1mmmt1mm1mmrttttmtm23tmtm0mmmtm0mtm2mmtt2t3m1mmm0t1m2mmmt23tm3mmm1m0mtm3mm2m0tt1mmmmt23tmtm3mmm1mtm0m3mtm2mm3ttt3mmmmm2m1ttmmm0ttt3mmmmmt23t3mm1m0mtmtmmt1mm1mm01tm21m30mmmmtm2mmtm23mmm3m2m1m0mt0t23m32mmmmmmtt3m2m1m0m3mmmmt3m2mt0mt1mmmm2mmt2mm0mmtt023mmmm023tmmm1mmmt3t2mmt2mmm2tmtmm01tmmtmmm23tmmtmm01mmt2mm2mmttt23tmmtm2mm1tmm0tmmt2mm2mm0t3ttmmm12tmmtmmm2mmt1mm3m1mmt23mm01mmt3m1mmttt3m1mmmmm23tmmm01tmmmmt3t3mm2mm2tmm01tmmtmmttmmt2mm3mm23tmmm01mmtmmttttmt3m1mm23tm3mmm1tm1mm0mt2mm02mmmtt2t3t0mmt3mmmmm1tt1m0mmt1mmmm0tmmt23tm3m2mmm01tm1mmmt2mm3m1m0mtm2mm2tt33m2m1mmmmm1tt1m2mmmm0ttmmmt23t3m2mm3m1m0mtm3mmtm2m1mm1tm1m0m2mm0tm2mmt3m1m0mtm3mm3t3mm2m1m0mtm3mm22mm1m02mmt2m1m0mm32mtm1mm2m01mmt3mm23tm3mmmm2ttt33m2m0m3m2m1mm2m31mmmmmm1ttt21mmmmmm0ttt2mmmmmrt0mtmmmmm2mt1m0mtt2m1m0mttmmmmm1mmt2mm2mmtt2tmmt1mm0mm2mt1mm1mmt23tmmm1mm23mm0mmtt2t3mm3mtmmt1m0mm1m0mm2t3mm3mmt1m0mm1m0mmt23tmmtmm1tmm0tmmtm2mm23tmmmt0mm1m0mmrttttmtm23tmmmmtt2mm02mmmt2mm02mmmtt2tm3mmtmmt02mm23mmm23mmmt230mm0mm10mmmt20m3mm1mm23mmmttt230mmm1mm230mm0mm1mm2t30mm0mm30mm0mmt1mm1mmt23tmmtmm1tmmm230mm0mm10mmmtttmttm2mmt2mm2t3mmmmttt2mm2mm2tmmmt23mmm230mmm1mmttt230mmm1mm230mmm10mmm2t30mmm30mmmt1mm1mmt23t0mmm0mm1tmmm230mmtmm1mmttttttttt12mm0q0;q1;2m010mmm2mm2m1m0m1mm2m1mm1mmmmttmmtm1mmtt1mm2mmt1mm1mmttt1mm1mm1mmt1mm1mmrttttmmttm012mmm1mmt120mt2mmmt0mmmtmm120mmmmtt120mt1mmmt0mm0m2mmtmm120mtmm0mmmt120tmmtm1mm0mtmm0mm120tmmtm2mm0mtmm0mtmmttt1t20m2mm0mm20mmmt0mmm120mm0mm0mmt120mm0mm0mm120mtmm0mm0mmt120mtmmt0mm0mm0mm120mm0mm0mmtttttttt0mt1mm2mmmmmmmtt1mm1mmt1t2mmmm12mmmtt1t20mmm20mmmtmm120tmmmm0mmt120mm0mmm120mm0mm0mmttt120mtmmtmm0mm120mm0mmmt120mm0mm0mm120mmmmt12tm0mm0mmtmm120mm0mmmttttmtt0mm0tmmm1mmttt0mmm0mmt01mmm1mmttt01mmm0mm01mmmt01mmm0mmttt01mmm0mm0tmmmt01mmmtt0mmmm"
theorem cC084 : scC08.run [] [qC084, qC085] tC084 nC084 = true := by decide +kernel

noncomputable def tC085 : Tr := srch% scC08 nC085 "rp0;rrrttttmmtm2mmtt24tmtmmmm2t4mmm1m0mmt24mmtm1mm24m3tmmm1m0mtm3mmttt24mm0mt4m2mm4m3m2mm24m3mm0mm2t34tmmtmmtmm42mm3mmt1m0mm1m0mtm2mmt2t44mm3mm34mmmt1m0mtmm1m0mmt24m3mm0mm24m3mm1m0mmtttttttm0mm3mmmmttmm2mmtt24mmm24mm1mmt24mmm4m12mmmttt24mm1mm24m3mm1mm2t4tmm3mm4m3mm1tmm0tmmmt2t4m3mm4mm0t1mmmtmmt124mmmm24m3mm1mmttttmtm13tmtmmm0mtmtmmtt3mtmm1mmtm3mmtt13mmm13tmm2mmmt0123tmmmmmm13m2tmmm0mmttt13mmm13m2mmmt13mmm13m2mmmt13m2mmm13m2mm0mmttttmt3m2mm13tm3mmm0mt1mm3m2mmtrtttm4mmmmmtmmt1mm13mmmtt1t3mmmtmm13m2mmtmmt13tmmmm13mmmtt1t3m2mm3m2tmmmt0mm0mm1t3m2mm3m2mmt0mm0mmt13tmmt2mm2mm0tmmtm1mm13tmm2mmt0mm0mmttttttttt02m1mmq0;2m11mm0m2mm2m0m0mm2m0mm0mmmmttmmt02mmm0mmtt02mmm02mtmmmt02mmm02m1mmmttt02m1mmm02mmm02mt1mmmmtt02mmm02mmm02m1mmmrttttmt3m2mm023tm3mmmmt0mm3m2mmtrtttm4mmmmmtmmt0mm03m2mmmtt0t3m2mmmtmm03m2mmmt03tmm1mmm03m1mmmtt0t3m2mm3m2tmm1mmtmm01t3m2mm3m2mmmtmmt03tmm1t2mm2mmmtm0mm03tmm2m1mmtmmtttttttt2mmmmmmmtm3mmt3m2tmm1ttmmmmt2mm3m2mmtt3tmm0t2mm2m1mmmt2m1mm3m2m1mmt3m12mmtm0mm13m2mm0mmttttmtmt2mmmttmmt1m02mmm2mmttt2mm2m1mm02tmm1mtmmmt2m1m0mm2m1mmttt2m1mm12mmmt2m1mm2m1mmtt2m1mm2m1mm2m1m0mmrtttttmmmtmttmmmtt20tmmm1tmmm20mm1mmt20mm10mmm20mm10mmmtttt20mm1mm2m1mm20mm1mmt20mm10mmm20mm10mmmt20mm10mm0mm120mm0mmmttttmtmt2tmmmmttm2m1m0tmmmtt0m1m2mm2mm2mmttt02mm2mm120mmmm2tmm10mmtmmt20mm1tmm0mm20mm1mmttt20mm10mmm20mm10mm0mmt20mm10mm0mm20mm1mmt2tm0mm10mmm20mm1tmm0mmttttmttmmmttmmtmmtttmm1mmt0mm1mmttt1mm1mm1mmt1mmtmmtttttttt0q1;q1;0mmmmmmtt0ttmmt00tm0tm00ttm0rtm0mmmmm0trtm0mmmm0rtm0mmmmmmmmmmm0rtmt0mmmtm0mmm0tm0tm0tm0tm0t0rtmtt0mmmmtm0mmmmrtmtt0mmmmtm0mmmtm0rtmtt0mmmmtm0mmmrtmtt0mmmm0tmmmmmmmmmrtt10mtm1m0mm0mt10mm0tm1mtmmtm1m0tm011mmtm10mmm1mmtm01mmm1m0mt10mtmm0t10m1mt0m1mtmmm0m1t0t1mmmmt0m0mmmt0tmmmt0m1mmmm1t01mtm01mtmmmm01mt0m1mtmmm1mtm0tmmmt0t10mmm10t10mmmrmtmmm1mm0tm10mtm101tm0mmmmmmmtm1mmrmtmmmt1m0m10m1mt0m1mtmmm0mrmtmmmm10mttmmmmmtt10tmmmrttmmmmm10mtmmt0mtt1t0mmmmmmm1mmmtm00rt0tmmt0mm0mtmmt0mm0mmt0mm0mmmtm0tr0mmmmmrtmttmmmmmtm00t00tm0tmtmtm0t0rmmmmrmmm0tmrmmmmmmmrtmmmmtmt0tm0tm0t0tm0rtmmmmrtmmmmmrtmmmmtm0tm0rtmmmmrtmmmmmmmrtmmmmmttt0t00rtt0mmmm0mmmmmmt00tt0t0mt0mt0t0mrtmmmmmrtmmmmmmmrtmmmmmmtrttmmmtmmmt0mt00mmmmmmm00tmmmm0t0tmmm0t0tm0tmtm0mmmm0r0t0mtmmt0mmmttm0tmmm0t0mtmm0mmt0mtmmm0tmmmmt0tm0mtmt0mmmm00r0tmt0mmmt0tmmm0tmm0mtmtmm0mmmtmr0tmt0m0mmm0tmtm0tmmmtm0mmmmt0m0mtm0mr00mtmm0tmt0mtmmmtmtmmmm0ttm0tm0t0r00mtmtmm0tm0mmtmmmmmr00mtmtmm0tm0mmtm0mmmmtm0r00mtmtmm0tm0mmtm0mmmmmmr00mtmtmm0ttmmtm0mmtm0mmmmt0mr00mtmtmmt0mm0tm0mmmmmt0mtt00mr00mtmm0t0mm0mmtmmmm0r00mtmm0t0mm0mmtmmmmr00mtmm0t0mm0mmtmmmmmm0r00mtmm0ttmm0mmtmmmmtm0tm0r00mtmm0ttmm0mmtmmmmr00mtmm0ttm0mm0mmtmmmmmtm0tm0t0tmt0tm0tm0r00mtmm0tmt0mmmmmmmmm0r00mtmm0tmt0mmmmmmtm0t0r00mtmm0tmt0mmmmmmmr00mtmm0tm0mtmmmmmtm0r00mtmm0tm0mtmtmmmmmmmr0tmtmm0ttm0mm0tm0mtmmttm01mt0mmmtm10mmm0m1mtt0mm01mtmm01m1mmm0mmtm0tmmm0mmmtmt0tm0tm00tr00mtmm0tm0tmmt0mm0t0mt0mmmmtm0t0mmm0tmtmmmmmmr00mtmm0tm0tmmt0mm0mtm0t0mmmtmmmmmtmr00mtmm0tm0tmmt0mm0t0mt0mtm0mmmmtm00mtmm0tmtmmmmmmmmm0r00mtmm0t0mm0tt0mmmmt0tmtm0m1t0mm0m1tmm0mm0mmmt0t0m10m1mmmm0t1mm10mtm10mmmmm0m0mt10tm0mmmm1mmmmmtm0t0t0r00mm0t0mm0mt0mm0mtmmmmmmr00mm0t0mm0mt0mm0mtmmmmmmr00mm0t0mm0mt0mmt0m0mmmmmmtm0tm0r00mm0t0mm0mt0mm0mtmmmmmmm0mmtmmt0rt0t10mtt1mm1mmt10mm0m1mmm0mtmtmmmt10t10mtmm0mtm1mm1m01mmmt01mmm1m0mm0tt0mm100mmm0mm101tmmtt0mmmmt101mtm0mtmmtm0mm0tm10mtm10mmmmm10m1mt01mmtm1mm0m1mt01mmmm0t10mt10mt10mmtmm1mmmmmmt10tm1mmmm10t10mtm10mmmmmtm101mmmm0mm0m0tmmmtm01tm1mmmm1t01m0mm1tmm0mmm0t10mt10mt1m0mmm0mt10m1mmmm10mmmm1mtmmt01t1m0tmmm1mm1tm0mmmm1t01m0mm01mmmm0m1tmtmmm0m1tmtmmt0mmmt0t1mmm1mm0tmm1mmmt0000t0ttmtmm0tmmmmtt000tmtttr0m0mtmmmmr0m0mtmmmmtr0m0mtmmmmmmmmmmmmmmm0mm0tt0tmm0mmm0mmttmmmttt0t0mm0mmm0tmmm0ttmmmttmmmt0tmmm0mm"
theorem cC085 : scC08.run [nC084] [qC086, qC0810] tC085 nC085 = true := by decide +kernel

noncomputable def tC086 : Tr := srch% scC08 nC086 "rtrttttttttzmmmtm1mmttm1mm1mtm001mmmmtrrttm3mmmtmmtttm2m1mm2ttmmmt1t12mtm1mmmtt2mmmm0mt2m1mmtmm1m0mmt2tmmm2tm12t2mmmmm1tmm0tm2mmmtmt2mm0mmttt1m001m0mm10mmmm1mm1mm1t1mmm0t1mmm0mmt10mm0t1m0mm0mmt1mmm1tmtt1mmmm0t0mm0m1tmmmt1mm1m0mmttt1t1mmm0t1mm1mmt1t1mmm0tmmm1m0mt1tmm0tmmm1m0m1mm01mt10mmm0mmt1m0mtmm1m0mt1mmm1ttmmtm1mm0tt0m1mm0mm01mmmt1tmm0tmmtmt1mm1mm1tmm0tmmt1m0mm1tmm0mmt1t1m0mm1mm0t10mmm1mmt1m0tmmm1tm1mm0tm10mmmt1mm1m0mtm1mm1t0mm1mm0t01mmm10mm0mm1tttmmmmt0tttt10mmmmmmmt1tmm01m0m0mmtm0mm1tmm0tt1m0mmmmtt1mmmtm1mmtt0m1m0mt1mmmm0mmttt1t1m0mm1mtmm0t10m0mmmt1mm0mmt1m0mm1t1mm1mm0tmmtmmt1m0t1mmm11mm0tmmtmm1m0m1m0mmt1t1mmm0tm0mmt1m0mmt0mmm1m0mtmmtt1m0mtm1mm1m0mtmm1tmm0tmmt1mmmttttmttm0mmtt1m0mmm1mmtrtmt2mm1mmtmtm2mmtt1m0mm1mm01tmmmmtt1m0mm1m0mm01tm1m0mmt1mm01mm1tmmmtm1tm1mmmttt1t1m0mm1t1mm0mm0tm10mmmtm1mm0t101mmm0m1mm01mm1tm0m1mmmt1t1mmm0tmmm1tm0mm0tm0mmt1mm1m0mm01t1m00mt1mmmt1t1mm0mt1mmm01tm0mtmmmm0mt1t1m0mmm0mm1m0mm0mmt10t10mmm0m1mtmmt1mm10tmmtmtm0mmm010mmmm0m1t1m0mt10mmmmm1t0mmm0tmmm0t1tm1tm01mmmmt0mmm101mttm10mm0mmmmtm10tt10mmm1mmmt01mmmmtm00mm101mmmmttmm01mtmmmt1t1mmm0t1m0mmmt01mt0mt1m1m0mmmmt1mmm0mm11mm0mtmmt1t1mmm0t1mmmtmm1tm1mm0tmmt1mmttmmmttt01t1mm0mmtm1mmt1mm1mm01mtmmttmmmt1tmm0mtmm1m0mmtt1m0mm1m0mmt1m0mm1m0mmttrttmttmmtm01mmmtt1tmm0ttt10mmmmmmm10tmmmmt10ttmmmt10mmm1mmtm0mmt10m0mm0m10mmm0m1mmttmt1tm0mmmt10mmm1m0mmtt10t1mmmtmm0m0mtmm10mmm1t0tmmmt0mm0mmt0tmmmt0m10mmm01m0mmmrtttmmttmmt1mmmtt1ttmm0mmm10mm0mmt1t0mmm1mm1mmtttmtm10mmmtmt1m0mmmtt1mm1mmt10mmtmm10mmmttmtmtmmttmmtmmttt0tm0mmt00mmt0t0mmt0mt0mmmmt0tr0mm0mmm0mt0mtmmm0mttm0mtm0m0tmrm0mmmmrm0mmmt0mt0m0mt0t0mrm0mmmmtrm0mmm0mrm0mmmmm00mtmm0tm00mmmm0tmmt0m0mm0m0mmt0tmmmm00tmtm0mmt0mtmtmmt0mt0mtmmmttmmmt0tmtmmm00t0tmmmmtmtmmmtt000t0mtmmmt000tmmmmtmtm0m0mmtt0m0m0mttm0mmmmmt00mmmtt000tmt00mmmmm0mtmtmm0mmmm0t0mmttmmmt0tmmmm0mm00mmmt0t0mtmm0mmtmm0tmmt0mmmttt0tmmt0mmm0mmt0mm0mmt0tmmtmmmttt0mtmmttt0mmmmmmmuttrttmttm0mmtt0m1mm0mtmm0mmtttm0mm0tmmtmmt0tmmtmtmm0tmmtmmtttmmtmttmm0mmttt0tmmm0mm0tmmtmmt0mtmtmm0mmtttmtmmttttmmmmtmtmmtttt1mmmmtmmtmmtttt0mm0mmtmmttmmmtttmmmtmmtttmmmmtttttmtmtmmttmmtmmttttmm1tmmmt0mmmttmtmmt1mmmttttmm1mmttmmmttmmtmmtttmmmmtuttttmttmtmmtmmtttm10tmm1tmmtm0m1mtmttmmm0mtm10mtmtmmmt1tmmm10mmmt1m0mm1tm0mmt0mmtmmttt1t0mm01t0mm1mtmmtmmtm1mmtm0mm1t01mtmmt1t1m01mmmm0tm10mt0mmmmtm10tm1mmmm1m0mt1mt0mmmm1m0mm1t0mt10mtmmmm0mtmmtm0mmt1tt1mmmmtmm10mmmtt1t0mm0mm0mm1mm1tm1mmtmmttt1t1mmmtmm1tmmtmmt1tmmm1mmtt1mm1mm1mmttttmtm1mmttt1mm11m0mtmmm1mm1ttmmmmtt1ttmtm01mmmt1t0mmm0mttmmm0mmtm0m1tmmmt1tt1mmmmm1mmtt11mmmm1tmmmttt1tmmtmm1mmt1mm1mmt1mm1mmtutttmtt1tmmmmtmmtt1mm1tmmmt1tm10mmmm1tmmmttt1tm1m0mmm1mm1tmmmt1tmmtmm1tmmmtttmtmmtt1tmmmtmmt1mmmttt10mmm1mm1t1mmmmt1mm1mmttttttttm0m0tm0mtm0mtm0tm0mtm0mtm0mummmt0mtm0tm0mummmummmumq0;mttm0mt0m0tm0mtm0mtm0mummmt0mtm0mt0mummm0ummmummmumq1;m00mtm0tm0tm0mummmumq2;mumq3;m0umq4;mt0umq5;mt0t0umq6;mumq6;mmmmm0umq7;t0tm0mtmtmmt0mtm0mt0mtm0mummmumq8;mumq9;mmt0tumq10;m0t0t0umq11;mt0umq11;mumq12;mm0t0umq12;mmmmmmmt0t0t0t0umq13;mmmmmmmmmm0t0mtm0mt0mtm0tm0mtm0mt0mummm0ummmummmumq14;mumq15;mumq16;0t0mtm0mtmtmm0mmt0t0mt0mt0mtm0mt0mummmummmumq17;mumq18;mumq19;mt0tumq20;m0t0tumq21;m0t0umq22;mumq21;m0umq21;mmmmmmmmmt0t0tm0tm0mtm0tm0mtm0ummmummmumq23;mumq24;mtumq25;m0t0tumq26;m0tumq26;m0t0umq27;mmmmmt0t0t0umq27;mmmmmmmmm0t0umq28;mt0t0tumq29;m0t0umq29;mumq29;m0umq29;mmmmmmmmmm0mm0t0t0tumq30;m0tt0umq31;mt00t0umq32;mmmmmm0t00t0umq33;mmmmmmmmmtt0t0tumq34;m0tumq35;m0t0umq36;mumq35;m0umq35;mmmmmmmmmmm0mmmmmtmtmmtt0t0mmmtmmt0mmmtmmttt00mmm00mmm0tmmmt0mmmttt0tmmmm0mmttmmmmtrttttttmmmt000tmtmrt0mmmtmmmmmm00t0tttttrm0mmmmmmmmmtmmmmttt0mt0mtm0mm0mtttttt0mmmmmmmm0mm0tm0mmtmtm0mm0t00ttmmmttmtm0mt0mtm0tm0mtmrmmmt0mtmrmmmrmmm0mrmmmmrt0tmmt01mtmmtm1m0mmrt0mt01mtmmt2mm2m1m0mtmm1m0mmmtmmmtt0m0m1mmm0mmt0mmtt0mmmmmt0mm0mmtttt0mmm00tm0tm0tmtm00r0mt0tmm0tmtmmttmmm0mm0m0mmmtmr0mt0tmm0tmtmmttmmm0mm0m0mmm0tmr0mt0tmm0tmtmmttmmm0m0mm0m0mmmmmmmmr0t1t0mm0m10tm1t0mtmmttt0mmmmmmttm0mmmtmmtmmt10m10mmtmtt0mmmm0mmmt1ttm1tmmm01t1tmtmtmm0mm1mmttmmmtmtmmtm0tm10mmmm1t1mmm0tmmttm1mmt0mmm0t1mmtmmtm1t1mmmmmt0tmmt0t0mt0t0mt0tr0m0tmmm0mmmmtr0m0tmmm0mmmr0m0tmmm0mmmmmtr0m0mttmmm0mmm0mt0mtr0m0mm0mmmmmmm0tr0tttmmmmtt0mmmm0mmmmtr0t0mmmt0mmm0mmmt0mt0t0tr0m0mm0mmmmtr0ttmmm0mtmm0mmmr0ttmmm0mm0mmmmmmm0mmmtt0tt0mm0mm0mmttmmt0mm0t0mmm0tmtmmmt00mmt0m0mtmmm0m0mmt0t0mmmt0mmm0tmmttmmmttt0mm0mmt0mm0mmtt0mmtmmmtttrtmrtmmmtt0mmmt0mm0mmtmtmmttttm0tm0tm0mtm0tm0tm0mtm0tmrmmmrmmmt0mt0mtmrmmmrmmmrmq37;mrmq38;mrmq39;mtt0mt0mtm0mtm0mtm0mtm0mrmmm0tm0mtm0mtm0mt0mrmmmrmmmrmq40;mrmq41;m0tt0rmq42;mt0t0rmq43;mt00trmq44;mrmq45;mtrmq45;mmmm0t00trmq44;mrmq46;mtrmq45;mmmmmmm00t0rmq47;mt0trmq48;m0trmq49;mmmt0trmq50;mmmmmmmmmm0tt0t0rmq51;mt0rmq52;mt0trmq53;m0t0trmq54;mmmmmmmm0t0t0t0trmq55;m0trmq56;mmmt0trmq57;mmmmmmmmmmmmmttmmmtt0mmmmttm0tm0tmtttmmmmt0mmttt0mmmmmtmm0tmmmtt0t0ttm0mmt0tm0mm0mtmt00mt0mmrm0mt0tmmmt0mmmmtmm0rm0mt0tmmmtt0mmmmmmrmummmmtmm0ttrmtummmmm0mmt0mmmmtmm0ttmmmt0mm0tmmmttt0mm0m0mm00tmmttm0mmt0mmm00mmm0ttt0mmmmmtmmttt0tmtmmm00mmt0mm0mmt0mt0mtm0mmm0m0mmtt0tmm0mm0mm0mmttt0mtmm0mmt0mmmt0mmmrttttttmmmtttm00mmmrttm1mtmmmm0mmt0tmmm0mmttt0mm0mm0tmmtm0mmtt0m0mm0mmt0mmmttt0mtm0mmt0mmmt0mm0mmt0mmtmmttttmmmmmttttttmt0tm0tm0mtm0mtm0mtmtm0m0tmrmmmrmmmt0mtm0mtm0tm0tm0mtmrmmmttm0mrmmmrmmmrmq58;mrmq59;mrmq60;tt0mtmt0m0m0tmtmmt0mtm0tmrmmmtrmmmrmmmt00mtmrmmmrmmmmmmm0t0rmq61;mt0t0rmq62;mt0trmq63;mt00trmq64;mrmq64;mmmmt0t0trmq65;mmmmmmmmmmmmttm0mtm0mmmttm0mmt0mm0mtm0mmttt0mt0tmmmtrmtmmmmm0mmt0mmtmmttt0mm0mmt0mmmttmmmtttmmmmtttttmtmrmrmtq66;mttmtmmmmrttm0mtmtmmtmtmmttmmtm0mmttmmmtttmmmtmmttmmtmmmm"
theorem cC086 : scC08.run [] [qC0811, qC0812, qC0813, qC0814, qC0815, qC0816, qC0817, qC0818, qC0819, qC0820, qC0821, qC0822, qC0823, qC0824, qC0825, qC0826, qC0827, qC0828, qC0829, qC0830, qC0831, qC0832, qC0833, qC0834, qC0835, qC0836, qC0837, qC0838, qC0839, qC0840, qC0841, qC0842, qC0843, qC0844, qC0845, qC0846, qC0847, qC0848, qC0849, qC0850, qC0851, qC0852, qC0853, qC0854, qC0855, qC0856, qC0857, qC0858, qC0859, qC0860, qC0861, qC0862, qC0863, qC0864, qC0865, qC0866, qC0867, qC0868, qC0869, qC0870, qC0871, qC0872, qC0873, qC0874, qC0875, qC0876, qC0877] tC086 nC086 = true := by decide +kernel

noncomputable def tC087 : Tr := srch% scC08 (root true 36) "trsutttttmtmtm2tmmmtttttt0mm2m1mm1mm1mm2mmtmmtmmttt2m1mm2m1t1mmmtm0mmt2t2mmt2m1mm22mm1m0mm01tmmtm2mmmt22m1tmmm12mm00mmm2t2m1m0mmm1t21mmmm0tmmmtt02mmt1mmt2mmm2m1mmt2m1mm2tmm1mmtttt2m1m0mm2m1m0mmt2tmm1tmm0tm2mm2mm0122mmtmmtmmt2mm2m0mmtt1tttttt2mmmmmmmm0m2m1m0mm2m1m0mm2m1mmtt2tmm1tmm0mmtt2m1m0mm2mm2m1mmt2m0mm1mmtttt2m1mm2m1mmt2mm2m1mmtt2m1mm1mmt2mm2m0mmttt2mm2mmt2mm1mmmttttmtmttm2mm2t0mmt2m1m0mmm1ttm0mmtmm00tmmttm1mmt2mmmttm2mm2tt2m1m0mm0mt2m1m0mm2m1m0m0mmm1ttm21mmm0m20mttmmmtm1m2mmt0tm20m0mm0mtm1mmtm2tm2tm2mmm1mm0t20mt20m0m20m2mmm1m0mtm2mm2m1m0m0m2tmmm1m0m0m2tmtm2mmm20mt2m0m1mt2mtmmmm0m1tm2m0m1mmt0m20m2tmtmmmm20mt0m2mmm1m0m2mmumt0tmmt0tmt0m3mmmttm3mm3tm3m2mm2tm3mm1m0mm0mt3tt3m1m0mmmm2m1ttmmm0tt3m2mmmmt23mm1mm3ttmmm2tt2mmmm1tmm0ttmmmtm2tmmmtttt1mmmmmmmmtttt2m1m0m2m1m0mtp0;tt2m1m0m0mt2m1t2m1m0mt2m1m0mummmmm0t20mt2m1m0mummmm10mt20m1ummmummm10mummm0ummmummm2m1m0mummm0mtummm20mummm10ummmummm0ummmummmt2m1m0m0m2m1ummmummmmummm0mt2m1m0t2m10mummm0mummm2m1m0mummmtummm2m1ummmummm2m1m0mt2m1m0ummmummm2m1m0mummmmmm1mmt120mmmm22mm1m0mmtt0mm2mmt2mm2m1m0mmtttt2m1m0mm2m1m0mmt2m1m0m0mm02m1tmmtmm2mmtt0tttttt12mmmmmmmmm0mm0mm2mmtt2m1mmt0mm2mmt2mmt2mm2mmtttt2m1mm2mmt2mm1mmtt2mm2mmtmmtttmmtmmmp1;p2;tstttttttzm0mmtmmtt10mmm0m1mm10m01mm1tmmm0tmmmtt01mm1t10mt01mmm0m110mmmm0mmmt0mm0mm010mmm10mmm01t0mmmt0mmt0mmmt101tmmtmm1tm0mmtm0mm0m1tm0mmm1t10m01mmm0mm0m1mm0tmmmtt01tmmt0mmm1t0tmm1mm0mt1mm1mmt0tmmmtt0mmm0mm01t0mmmtmm10t1mmmt1tmmm1m0mmt0mm0m1mmt01tmmtmm1t0m1mm0m1mmt0mm0mm01tmmm1t0mt1mmm0mmtt0mmmmtt0t10mmm1mmt1t0mm0mm0mm10mm0mm01tmmtmm1t0mm0mmt0mm0mmt0m1t0mm0mmtmmt0m10mmmmtttttmtmmttt0mmm010mmmm0t10m1m0mtm1mmmm1t0tmmmmt01tm0m1mmmtm1mm01mmmtt01tmmm1t0mmmm01tmmtmm1tmmmt010tmm1tmmmm1t1mm0m1mm0mm0t1ttt0mmmmmm1mm110t0mmmmtmm0mmtt01tmmtmmt10m1tmmmtmm1tt0m1mmmmt1mmm01tmmtmm1t0mm0mmtm0mmt01tmmtmm1t0mm0mmt1mm0mm01tmmm1t0mmmtt0mmmmttt01mm1tmmm01mm10mmm01tmmtmm1t0mmmtmmt0m1tmmtmmt0m1mmmtttttmt0mtmmmtm0mmtt0mmmtmmtt0mm0mmtmmtttmmmmtmmtp3;ttt0t0mmmtmm0mt0mm0mm0tmmtt0mmmmtt0mtmmmmp4;m"
theorem cC087 : scC08.run [nC080, nC081, nC083, nC085, nC086] [] tC087 (root true 36) = true := by decide +kernel

noncomputable def tC088 : Tr := srch% scC08 nC088 "ttttmtmmttmmrtt0mm0t1t0mm0mmmmt01tm1mmmtm0mmuttq0;mmmmttt0mt0mm0mm0m0mm0mm01mmmmt0mm0mmrrtttmmt1mm1mmtt01mmttm1mm1m0mt1mm1m0mtm1mm1m0mt1m0mt1m0mtt1mm1m0mttt1mmmmmt01mm2m1m0mtm2mm1m0m2m1m0mt2m1m0mtmt2mm2m1mm2m1m0mt2m1m0mt2m1mm2m1m0mrt0mt0mmmmt0m0mt0mttm0mtm0mm0tmmrt0mtmmmmmttmmmmmt2m1m0m2m1m0mrtt0m0mtm0mtm0mmmmt0m0mt0mttm0m0mm0tmmrt0mtmmmmmmmmm1m0mt1m0mt2m1m0mt2m1m0mtmt2mm2m1mm2m1m0mt2m1m0mt2m1mm2m1m0mrtt0m0mtmt0m0m0mmmmmt0mt0m0tmmrt0mtmmmmmmmm2m1m0mt2m1m0mrtt0m0mtmt0m0m0mmmmmt0mt0m0tmmrt0mtmmmmmmmm2m1m0mrtt0m0mtmttmmmmmt0mt0m0tmmrt0mtmmmmmmmm2m1m0mt2m1m0mt2m1m0mt2m1m0mrtt0m0mtmtttmmmmmmt0mt0m0tmmrt0mtmmmmmmmm2m1m0mrtt0m0mtmtttmmmmmmt0mt0m0mrt0mtmmmmmmmm2m1m0mt2m1m0mrtt0mt0mmmmmtt0m0mt0m0tmmrt0mtmmmmmtmmmmm2m1m0mrtt0mt0mmmmmtt0m0mt0m0tmmrt0mtmmmmmmmmm2m1m0mt2m1m0mt2m1m0mrtt0mt0m0mtm0m0mmmmmtt0m0mt0mrt0mtmmmmmmmmm2m1m0mrtt0mt0m0mtmtmmmmmtt0mt0m0mrt0mtmmmmmmmmm2m1m0mt2m1m0mrtt0mt0m0m0mtmtmmmmmtt0mt0m0mrt0mtmmmmmmmmm2m1m0mrtt0mt0m0m0mtmttmmmmmmtt0mt0m0mrt0mtmmmmmmmmm1m0mt2m1m0mt2m1m0mt2m1m0mt2m1m0mrtt0mt0mtmmmmmtt0mt0m0mrt0mtmmmmmmmmm2m1m0mrtt0mt0mtmmmmmtt0mt0m0mtrt0mtmmmmmmmmmm2m1m0mt2m1m0mrtt0mt0mt0m0mmmmmmtt0mt0mt0mrt0mtmmmmmmmmmm1m0mrtt0mt0mt0m0m0mmmmmmtt0mtt0m0mrt0mtmmmmmmmmmm2m1m0mt2m1m0mt1m0mrtt0mtt0mtmmmmmmtt0mtt0m0mtrt0mtmmmmmmmmmmm2m1m0mrtt0mtt0mtmmmmmmtt0mtt0mt0mrt0mtmmmmmmmmmmm1m0mt2m1m0mrtt0mtt0mttmmmmmmmtt0mtt0mt0mttrt0mtmmmmmmmmmmmmm2m1m0mrmttt0mtmmmmmm2m1m0mt2m1m0mt2m1m0mt2m1m0mrmttmmmm2m1m0mrmttmmmmt2m1m0m2m1m0mrmtmmm1m0m2m1m0mrmtmmm2m1m0mt2m1m0mt2m1m0mrmtmmm2m1m0mrmtmmm2m1m0mt2m1m0mrmtmmm2m1m0mrmtmmmtt1m0m1m0m2m0mt2m1m0mt2m1m0mt2m1m0mt2m1m0mrmtmmm2m1m0mrmtmmm2m1m0mt2m1m0mrmtmmm2m1m0mrmtmmm2m1m0mt2m1m0mt2m1m0mrmmm1m0mrmmm2m1m0mt2m1m0mrmmm2m1m0mrmmm2m1m0mt2m1m0mt2m1m0mt2m1m0mrmtmmm2m1m0mrmmm2m1m0mt2m1m0mrmmm2m1m0mrmmmt2m1m0mt2m1m0m2m1m0mrmmm2m1m0m2m1m0mrmmmmmmt1mm12mm0mmtttmtm2mmtt1mm1mm1mmtrrttttm4m2mmmmmtmtm3mmttt2m1mm023tm2mmm1mmtm2mmtt2mmmmtm2mmmtt1mmm1mmt12mm0mm2t2mmm1tmm0mtmmrttmtmtmmtt12mmm2m1mmt12mmm120mm0mmmttttm1mmtmmt12tm0m1mmmtm0mmt2mmmtt12mmm20mm10mm0mmt120mm0mm0mm120mm0mmmttt0mmmtmmt0mm0mmttmttm1mmt1m0mm11tm1mmmmrtrrttttmtm2mm4mmmmmttt1mm1mmt13t1mmt1mmmm0mt1mmt1mmmttmmmtm01mmmmtt020mmmmm01mmmt2tmm1m0mtmm12t0mmt0mmmtmm0mtmmttm2mmt2m1m0mmt22mm1mm2t2mmm1mmt1mmt1mm0mmttt0mm00tmmmm0t00mmmt00tm0mtmt0mmmmmmttmmmt0mm0tm0tmmmmrttt01t01mmmt0mmmtm0mmtmm1tmm00t1mmmtmmt0mmt1mmmt01tm0mmttmmmtm0mm011mtmmt0mmmt0mm01mmmtt01mmt01mmm1tmm0mtm0mm01t0mm1mmmt1m0m1m0mmt1m0mmm0t11mmm1mmt0mm1mmttt0t11mmm11mtmmtmmtmm1tmmt01mm1mm0m1mmt1tmm0mm1tm1mm0mtmmtt1m0mm1tm1mm0m1mmt1m0m1mm1m0m1mmttt0tmmtm0mm0mmt00mmm0mmt0tmmm0mm"
theorem cC088 : scC08.run [] [qC0878] tC088 nC088 = true := by decide +kernel

noncomputable def tC089 : Tr := srch% scC08 (root false 36) "trtttttmmtmt0tmttmmmm0mtmt0mmmtt0tmmm0tm0t0mm0mmmmt0t0t0mmmm0mmm0t0mm0mmtm0mmrttt1t0tmmmt1m0mm1mm0t0t1mmm1mmtt0m1mmmmt1m0mtmm1tmm0mm1t1mm1mm0t0mm0mmt1ttmmm0ttmmmtm1mmt0m1m0mm1mmt1t1m0mm1m0mm0t10mm0mm01mm1mmt01mmm01mmm11tmmt0mm0mm0t10mm0mtmm1m0mtmmt01mtmmm1tmm0tmmt1mmmtt11mm00mmt01t1mm1mtmmtm1mmt1mm1mm11mm0tmm0t1mm1mmtmm1t1mm1mm0tmmt0m1m0mtt1mmm1mmt1m0m1mmm0t10mm1mm1m1mmt1mm1m0mmttt1t1m0mmt1mmm0tm0mmtmm01tmmtmmt1mmt0mmmt1tm1mm0t1mm1mmtm1mm10tmmtmm0t0mm10mm0mmt1mm1m0mmtt1m0mt1m0mm01tmmmtm1mm1t1mm1mm0tmmt0m0mmt0mmm1t0mmmt00mm1mm0m0mmttt0mm0mmt0tmmm0mmt0tmmm0mmttt0t0mmmtmm0mt0mmm0tmmtmmtt0mmmmtp0;ttt0mt0mmm0mtmm0ttmmmtmmtt0mt0mmmmmrtttttmmtt00tmmmmt0m0tmmm00ut0tmmmmmtt00t0tm0tm0tm0ummmmmmmttt000ummm0ummmmmmmmmmmmmtm0t0tm0t0tm0ummmtm0ummmummmmummmtm0tm0t0ummmmummmtm0ummmmmmummmtm0tm0t0tm0tm0ummmmmmummmmmmuttt1mmmmtm1mmtmmut1ttmmt1mmmtmm1tmmmt1mm1mmt0mm0mmtt0ttmm0mtmtmmttmm0tmmm0mt0mtmmmt0tmm0mmt0m0mm0m0mmttt0tm0mmt0mmm0mtmmt0mtmm0mmt0mm0mmttt0mmtmmmmtttttmt0tmmmmttmt0mm0mmt0mm0m0mmttt0tmmt0mm0mm0tmt0mmm0mtmmrt0mtmt0mmm01mmmt1m0m1m0mm1mm0mmt0ttmm0mmtm0tmmm0t0mmmt0tm0mmm0mt00mmmmttt0m0mm0mmt0mttmmm0mmt0mtmm0mmttt0mmtmmmmtrttttmtmmuttmstt0m0mm0mmtmmmmtmmttmmtmmtt0mmtt0m00mmmmmtm0mmtttt0mm0mm0mmttmmmt0mm0mmttt0mmmtmmttmmmtttttmmtmmttmmtm0mmttt0mmmtmmtt0mmm0mmtttm0mmt0mmmtmmttttmmttmmtmmtttmmmtmmttmmmmm"
theorem cC089 : scC08.run [nC088] [] tC089 (root false 36) = true := by decide +kernel

end AK
