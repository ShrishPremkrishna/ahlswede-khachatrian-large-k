import Cert.TC090

/-! # The search tree of box C09, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC090 : Tr := tieT% scC09 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmABECmAECmBAAmEmmmmmmmmmmCDEmEDmAECBDmACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBEAAmCDAmmmmmmmmmmAEmmmmmmmBmAmmmmmm"
noncomputable def fC090a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "BmBmm")
noncomputable def fC090b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC090c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC090d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC090e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC090 : qC090.run scC09 [] aC090 [fC090a, fC090b, fC090c, fC090d, fC090e] = true := by decide +kernel

noncomputable def aC091 : Tr := tieT% scC09 5 0 "AmBmBCmCDmDEmEAECDBAECDBEAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC091a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC091b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC091c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC091d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC091e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC091 : qC091.run scC09 [] aC091 [fC091a, fC091b, fC091c, fC091d, fC091e] = true := by decide +kernel

noncomputable def aC092 : Tr := tieT% scC09 5 0 "AmBmBCmCDmDEmEADCEBADCEBDAAmCmmmmmmmmmmmmmmmmmm"
noncomputable def fC092a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC092b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC092c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC092d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC092e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC092 : qC092.run scC09 [] aC092 [fC092a, fC092b, fC092c, fC092d, fC092e] = true := by decide +kernel

noncomputable def aC093 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC093a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC093b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC093c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC093d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC093e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC093 : qC093.run scC09 [] aC093 [fC093a, fC093b, fC093c, fC093d, fC093e] = true := by decide +kernel

noncomputable def aC094 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC094a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC094b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC094c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC094d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC094e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC094 : qC094.run scC09 [] aC094 [fC094a, fC094b, fC094c, fC094d, fC094e] = true := by decide +kernel

noncomputable def aC095 : Tr := tieT% scC09 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC095a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC095b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC095 : qC095.run scC09 [] aC095 [fC095a, fC095b] = true := by decide +kernel

noncomputable def aC096 : Tr := tieT% scC09 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC096a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "m")
noncomputable def fC096b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC096c : Tr × Tr := (tieT% scC09 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC09 3 6 "m")
theorem rC096 : qC096.run scC09 [qC095] aC096 [fC096a, fC096b, fC096c] = true := by decide +kernel

noncomputable def aC097 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC097a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC097b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC097c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC097 : qC097.run scC09 [] aC097 [fC097a, fC097b, fC097c] = true := by decide +kernel

noncomputable def aC098 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC098a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC098b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC098c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC098 : qC098.run scC09 [] aC098 [fC098a, fC098b, fC098c] = true := by decide +kernel

noncomputable def aC099 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC099a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC099b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC099c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC099d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC099e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC099 : qC099.run scC09 [] aC099 [fC099a, fC099b, fC099c, fC099d, fC099e] = true := by decide +kernel

noncomputable def aC0910 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0910a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0910b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0910c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0910d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0910e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0910 : qC0910.run scC09 [] aC0910 [fC0910a, fC0910b, fC0910c, fC0910d, fC0910e] = true := by decide +kernel

noncomputable def aC0911 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0911a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0911b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0911c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0911d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0911e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0911 : qC0911.run scC09 [] aC0911 [fC0911a, fC0911b, fC0911c, fC0911d, fC0911e] = true := by decide +kernel

noncomputable def aC0912 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0912a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0912b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0912c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0912d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0912e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0912 : qC0912.run scC09 [] aC0912 [fC0912a, fC0912b, fC0912c, fC0912d, fC0912e] = true := by decide +kernel

noncomputable def aC0913 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0913a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0913b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0913c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0913d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0913e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0913 : qC0913.run scC09 [] aC0913 [fC0913a, fC0913b, fC0913c, fC0913d, fC0913e] = true := by decide +kernel

noncomputable def aC0914 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0914a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0914b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0914c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0914d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0914e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0914 : qC0914.run scC09 [] aC0914 [fC0914a, fC0914b, fC0914c, fC0914d, fC0914e] = true := by decide +kernel

noncomputable def aC0915 : Tr := tieT% scC09 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC0915a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0915b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0915 : qC0915.run scC09 [] aC0915 [fC0915a, fC0915b] = true := by decide +kernel

noncomputable def aC0916 : Tr := tieT% scC09 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC0916a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "m")
noncomputable def fC0916b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC0916c : Tr × Tr := (tieT% scC09 3 5 "AmBmBABABABAq0;BmttAAmmmmmmBmAAmmmmmmmm", tieT% scC09 3 6 "m")
theorem rC0916 : qC0916.run scC09 [qC0915] aC0916 [fC0916a, fC0916b, fC0916c] = true := by decide +kernel

noncomputable def aC0917 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC0917a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC0917b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC0917c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC0917 : qC0917.run scC09 [] aC0917 [fC0917a, fC0917b, fC0917c] = true := by decide +kernel

noncomputable def aC0918 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0918a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0918b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0918c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0918d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0918e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0918 : qC0918.run scC09 [] aC0918 [fC0918a, fC0918b, fC0918c, fC0918d, fC0918e] = true := by decide +kernel

noncomputable def aC0919 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0919a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0919b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0919c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0919d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0919e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0919 : qC0919.run scC09 [] aC0919 [fC0919a, fC0919b, fC0919c, fC0919d, fC0919e] = true := by decide +kernel

noncomputable def aC0920 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0920a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0920b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0920c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0920d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0920e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0920 : qC0920.run scC09 [] aC0920 [fC0920a, fC0920b, fC0920c, fC0920d, fC0920e] = true := by decide +kernel

noncomputable def aC0921 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0921a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0921b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0921c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0921d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0921e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0921 : qC0921.run scC09 [] aC0921 [fC0921a, fC0921b, fC0921c, fC0921d, fC0921e] = true := by decide +kernel

noncomputable def aC0922 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC0922a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC0922b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC0922c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC0922 : qC0922.run scC09 [] aC0922 [fC0922a, fC0922b, fC0922c] = true := by decide +kernel

noncomputable def aC0923 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC0923a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC0923b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC0923c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC0923 : qC0923.run scC09 [] aC0923 [fC0923a, fC0923b, fC0923c] = true := by decide +kernel

noncomputable def aC0924 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0924a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0924b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0924c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0924d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0924e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0924 : qC0924.run scC09 [] aC0924 [fC0924a, fC0924b, fC0924c, fC0924d, fC0924e] = true := by decide +kernel

noncomputable def aC0925 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0925a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0925b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0925c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0925d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0925e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0925 : qC0925.run scC09 [] aC0925 [fC0925a, fC0925b, fC0925c, fC0925d, fC0925e] = true := by decide +kernel

noncomputable def aC0926 : Tr := tieT% scC09 2 0 "Amm"
noncomputable def fC0926a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0926b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0926 : qC0926.run scC09 [] aC0926 [fC0926a, fC0926b] = true := by decide +kernel

noncomputable def aC0927 : Tr := tieT% scC09 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC0927a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0927b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0927 : qC0927.run scC09 [] aC0927 [fC0927a, fC0927b] = true := by decide +kernel

noncomputable def aC0928 : Tr := tieT% scC09 2 0 "AmBmBABABBAAmmmAmmmmmmm"
noncomputable def fC0928a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0928b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0928 : qC0928.run scC09 [] aC0928 [fC0928a, fC0928b] = true := by decide +kernel

noncomputable def aC0929 : Tr := tieT% scC09 2 0 "Amm"
noncomputable def fC0929a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0929b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0929 : qC0929.run scC09 [] aC0929 [fC0929a, fC0929b] = true := by decide +kernel

noncomputable def aC0930 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0930a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0930 : qC0930.run scC09 [] aC0930 [fC0930a] = true := by decide +kernel

noncomputable def aC0931 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0931a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0931 : qC0931.run scC09 [] aC0931 [fC0931a] = true := by decide +kernel

noncomputable def aC0932 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0932a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0932 : qC0932.run scC09 [] aC0932 [fC0932a] = true := by decide +kernel

noncomputable def aC0933 : Tr := tieT% scC09 1 0 "AmAAsAAmmAtmmmAAmAmttttA0ttA0q0;m0mq0;Am0mmAm0mmm0mttA0q1;m0mq2;Am0mmAm0mmAm0mmAm0mmmmmAAmmmmm"
noncomputable def fC0933a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0933 : qC0933.run scC09 [qC0930, qC0931, qC0932] aC0933 [fC0933a] = true := by decide +kernel

noncomputable def aC0934 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0934a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0934 : qC0934.run scC09 [] aC0934 [fC0934a] = true := by decide +kernel

noncomputable def aC0935 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0935a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0935 : qC0935.run scC09 [] aC0935 [fC0935a] = true := by decide +kernel

noncomputable def aC0936 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0936a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0936 : qC0936.run scC09 [] aC0936 [fC0936a] = true := by decide +kernel

noncomputable def aC0937 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0937a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0937 : qC0937.run scC09 [] aC0937 [fC0937a] = true := by decide +kernel

noncomputable def aC0938 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0938a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0938 : qC0938.run scC09 [] aC0938 [fC0938a] = true := by decide +kernel

noncomputable def aC0939 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0939a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0939 : qC0939.run scC09 [] aC0939 [fC0939a] = true := by decide +kernel

noncomputable def aC0940 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0940a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0940 : qC0940.run scC09 [] aC0940 [fC0940a] = true := by decide +kernel

noncomputable def aC0941 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0941a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0941 : qC0941.run scC09 [] aC0941 [fC0941a] = true := by decide +kernel

noncomputable def aC0942 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0942a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0942 : qC0942.run scC09 [] aC0942 [fC0942a] = true := by decide +kernel

noncomputable def aC0943 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0943a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0943 : qC0943.run scC09 [] aC0943 [fC0943a] = true := by decide +kernel

noncomputable def aC0944 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0944a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0944 : qC0944.run scC09 [] aC0944 [fC0944a] = true := by decide +kernel

noncomputable def aC0945 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0945a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0945 : qC0945.run scC09 [] aC0945 [fC0945a] = true := by decide +kernel

noncomputable def aC0946 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0946a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0946 : qC0946.run scC09 [] aC0946 [fC0946a] = true := by decide +kernel

noncomputable def aC0947 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0947a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0947 : qC0947.run scC09 [] aC0947 [fC0947a] = true := by decide +kernel

noncomputable def aC0948 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0948a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0948 : qC0948.run scC09 [] aC0948 [fC0948a] = true := by decide +kernel

noncomputable def aC0949 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0949a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0949 : qC0949.run scC09 [] aC0949 [fC0949a] = true := by decide +kernel

noncomputable def aC0950 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0950a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0950 : qC0950.run scC09 [] aC0950 [fC0950a] = true := by decide +kernel

noncomputable def aC0951 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0951a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0951 : qC0951.run scC09 [] aC0951 [fC0951a] = true := by decide +kernel

noncomputable def aC0952 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0952a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0952 : qC0952.run scC09 [] aC0952 [fC0952a] = true := by decide +kernel

noncomputable def aC0953 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0953a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0953 : qC0953.run scC09 [] aC0953 [fC0953a] = true := by decide +kernel

noncomputable def aC0954 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0954a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0954 : qC0954.run scC09 [] aC0954 [fC0954a] = true := by decide +kernel

noncomputable def aC0955 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0955a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0955 : qC0955.run scC09 [] aC0955 [fC0955a] = true := by decide +kernel

noncomputable def aC0956 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0956a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0956 : qC0956.run scC09 [] aC0956 [fC0956a] = true := by decide +kernel

noncomputable def aC0957 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0957a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0957 : qC0957.run scC09 [] aC0957 [fC0957a] = true := by decide +kernel

noncomputable def aC0958 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0958a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0958 : qC0958.run scC09 [] aC0958 [fC0958a] = true := by decide +kernel

noncomputable def aC0959 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0959a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0959 : qC0959.run scC09 [] aC0959 [fC0959a] = true := by decide +kernel

noncomputable def aC0960 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0960a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0960 : qC0960.run scC09 [] aC0960 [fC0960a] = true := by decide +kernel

noncomputable def aC0961 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0961a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0961 : qC0961.run scC09 [] aC0961 [fC0961a] = true := by decide +kernel

noncomputable def aC0962 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0962a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0962 : qC0962.run scC09 [] aC0962 [fC0962a] = true := by decide +kernel

noncomputable def aC0963 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0963a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0963 : qC0963.run scC09 [] aC0963 [fC0963a] = true := by decide +kernel

noncomputable def aC0964 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0964a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0964 : qC0964.run scC09 [] aC0964 [fC0964a] = true := by decide +kernel

noncomputable def aC0965 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0965a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0965 : qC0965.run scC09 [] aC0965 [fC0965a] = true := by decide +kernel

noncomputable def aC0966 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0966a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0966 : qC0966.run scC09 [] aC0966 [fC0966a] = true := by decide +kernel

noncomputable def aC0967 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0967a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0967 : qC0967.run scC09 [] aC0967 [fC0967a] = true := by decide +kernel

noncomputable def aC0968 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0968a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0968 : qC0968.run scC09 [] aC0968 [fC0968a] = true := by decide +kernel

noncomputable def aC0969 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0969a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0969 : qC0969.run scC09 [] aC0969 [fC0969a] = true := by decide +kernel

noncomputable def aC0970 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0970a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0970 : qC0970.run scC09 [] aC0970 [fC0970a] = true := by decide +kernel

noncomputable def aC0971 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0971a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0971 : qC0971.run scC09 [] aC0971 [fC0971a] = true := by decide +kernel

noncomputable def aC0972 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0972a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0972 : qC0972.run scC09 [] aC0972 [fC0972a] = true := by decide +kernel

noncomputable def aC0973 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0973a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0973 : qC0973.run scC09 [] aC0973 [fC0973a] = true := by decide +kernel

noncomputable def aC0974 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0974a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0974 : qC0974.run scC09 [] aC0974 [fC0974a] = true := by decide +kernel

noncomputable def aC0975 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0975a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0975 : qC0975.run scC09 [] aC0975 [fC0975a] = true := by decide +kernel

noncomputable def aC0976 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0976a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0976 : qC0976.run scC09 [] aC0976 [fC0976a] = true := by decide +kernel

noncomputable def aC0977 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0977a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0977 : qC0977.run scC09 [] aC0977 [fC0977a] = true := by decide +kernel

noncomputable def aC0978 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0978a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0978 : qC0978.run scC09 [] aC0978 [fC0978a] = true := by decide +kernel

noncomputable def aC0979 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0979a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0979 : qC0979.run scC09 [] aC0979 [fC0979a] = true := by decide +kernel

noncomputable def aC0980 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0980a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0980 : qC0980.run scC09 [] aC0980 [fC0980a] = true := by decide +kernel

noncomputable def aC0981 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0981a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0981 : qC0981.run scC09 [] aC0981 [fC0981a] = true := by decide +kernel

noncomputable def aC0982 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0982a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0982 : qC0982.run scC09 [] aC0982 [fC0982a] = true := by decide +kernel

noncomputable def aC0983 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0983a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0983 : qC0983.run scC09 [] aC0983 [fC0983a] = true := by decide +kernel

noncomputable def aC0984 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0984a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0984 : qC0984.run scC09 [] aC0984 [fC0984a] = true := by decide +kernel

noncomputable def aC0985 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0985a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0985 : qC0985.run scC09 [] aC0985 [fC0985a] = true := by decide +kernel

noncomputable def aC0986 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0986a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0986 : qC0986.run scC09 [] aC0986 [fC0986a] = true := by decide +kernel

noncomputable def aC0987 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0987a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0987 : qC0987.run scC09 [] aC0987 [fC0987a] = true := by decide +kernel

noncomputable def aC0988 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0988a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0988 : qC0988.run scC09 [] aC0988 [fC0988a] = true := by decide +kernel

noncomputable def aC0989 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0989a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0989 : qC0989.run scC09 [] aC0989 [fC0989a] = true := by decide +kernel

noncomputable def aC0990 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0990a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0990 : qC0990.run scC09 [] aC0990 [fC0990a] = true := by decide +kernel

noncomputable def aC0991 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0991a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0991 : qC0991.run scC09 [] aC0991 [fC0991a] = true := by decide +kernel

noncomputable def aC0992 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0992a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0992 : qC0992.run scC09 [] aC0992 [fC0992a] = true := by decide +kernel

noncomputable def aC0993 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0993a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0993 : qC0993.run scC09 [] aC0993 [fC0993a] = true := by decide +kernel

noncomputable def aC0994 : Tr := tieT% scC09 1 0 "Amm"
noncomputable def fC0994a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC0994 : qC0994.run scC09 [] aC0994 [fC0994a] = true := by decide +kernel

noncomputable def aC0995 : Tr := tieT% scC09 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC0995a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0995b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0995 : qC0995.run scC09 [] aC0995 [fC0995a, fC0995b] = true := by decide +kernel

noncomputable def aC0996 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC0996a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC0996b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC0996c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC0996 : qC0996.run scC09 [] aC0996 [fC0996a, fC0996b, fC0996c] = true := by decide +kernel

noncomputable def aC0997 : Tr := tieT% scC09 2 0 "AmBmBABABBAAmmmmmmmmm"
noncomputable def fC0997a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "m")
noncomputable def fC0997b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC0997 : qC0997.run scC09 [] aC0997 [fC0997a, fC0997b] = true := by decide +kernel

noncomputable def aC0998 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmACmmmAAmCmmACmmmCAmAmmmCBAmAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC0998a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC0998b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC0998c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC0998 : qC0998.run scC09 [] aC0998 [fC0998a, fC0998b, fC0998c] = true := by decide +kernel

noncomputable def aC0999 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC0999a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC0999b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC0999c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC0999d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC0999e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC0999 : qC0999.run scC09 [] aC0999 [fC0999a, fC0999b, fC0999c, fC0999d, fC0999e] = true := by decide +kernel

noncomputable def aC09100 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC09100a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC09100b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC09100c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC09100d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC09100e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC09100 : qC09100.run scC09 [] aC09100 [fC09100a, fC09100b, fC09100c, fC09100d, fC09100e] = true := by decide +kernel

noncomputable def aC09101 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC09101a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC09101b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC09101c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC09101d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC09101e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC09101 : qC09101.run scC09 [] aC09101 [fC09101a, fC09101b, fC09101c, fC09101d, fC09101e] = true := by decide +kernel

noncomputable def aC09102 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC09102a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC09102b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC09102c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC09102d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC09102e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC09102 : qC09102.run scC09 [] aC09102 [fC09102a, fC09102b, fC09102c, fC09102d, fC09102e] = true := by decide +kernel

noncomputable def aC09103 : Tr := tieT% scC09 2 0 "AmBAABmBmBmAAmAmmmmmBABABBAAmAmAmBmmmAAmAmmABmmmBAmmmBmBAmmmmBmABAmmmBmmm"
noncomputable def fC09103a : Tr × Tr := (tieT% scC09 2 1 "m", tieT% scC09 2 2 "BmBmm")
noncomputable def fC09103b : Tr × Tr := (tieT% scC09 2 3 "m", tieT% scC09 2 4 "m")
theorem rC09103 : qC09103.run scC09 [] aC09103 [fC09103a, fC09103b] = true := by decide +kernel

noncomputable def aC09104 : Tr := tieT% scC09 1 0 "AmAAAAmAmmmmm"
noncomputable def fC09104a : Tr × Tr := (tieT% scC09 1 1 "m", tieT% scC09 1 2 "m")
theorem rC09104 : qC09104.run scC09 [] aC09104 [fC09104a] = true := by decide +kernel

noncomputable def aC09105 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBABABBAAmAmAmBmmmAAmAmmABmmmBAmmmBmBAmmmmBmABAmmmBmmm"
noncomputable def fC09105a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC09105b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC09105c : Tr × Tr := (tieT% scC09 3 5 "AmBAABmBmBmABmAq0;tmAtAmmmmmmmBABABABAq0;BAttmBmmtAmmmmttAAtmBmmBmmBmAmmABmmmAAmtmmmAq1;tmAtAmmmmBmAAtmBmmBmmBmAmmAmmBmABAmmmBmAmmmBmABAmmmBmBmmm", tieT% scC09 3 6 "m")
theorem rC09105 : qC09105.run scC09 [qC09103, qC09104] aC09105 [fC09105a, fC09105b, fC09105c] = true := by decide +kernel

noncomputable def aC09106 : Tr := tieT% scC09 3 0 "AmBAABmBmBmAAmAmmmmmBCAABCmCmCmABAmAmmmmmmmCABCABCBAAmAmCmmmAAmCmmACmmmCAmmmCBAmmmmBmACmmmmmBmCmAmmmm"
noncomputable def fC09106a : Tr × Tr := (tieT% scC09 3 1 "m", tieT% scC09 3 2 "BmBmm")
noncomputable def fC09106b : Tr × Tr := (tieT% scC09 3 3 "m", tieT% scC09 3 4 "m")
noncomputable def fC09106c : Tr × Tr := (tieT% scC09 3 5 "m", tieT% scC09 3 6 "m")
theorem rC09106 : qC09106.run scC09 [] aC09106 [fC09106a, fC09106b, fC09106c] = true := by decide +kernel

noncomputable def aC09107 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC09107a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC09107b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC09107c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC09107d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC09107e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC09107 : qC09107.run scC09 [] aC09107 [fC09107a, fC09107b, fC09107c, fC09107d, fC09107e] = true := by decide +kernel

noncomputable def aC09108 : Tr := tieT% scC09 5 0 "Amm"
noncomputable def fC09108a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "m")
noncomputable def fC09108b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC09108c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC09108d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC09108e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC09108 : qC09108.run scC09 [] aC09108 [fC09108a, fC09108b, fC09108c, fC09108d, fC09108e] = true := by decide +kernel

noncomputable def aC09109 : Tr := tieT% scC09 5 0 "AmBAABmBmBmAAmBmCmCCCCmmmmmmmmBCEmECmAEBCmABECmAAmEmmmmmmmmmmCDEmEDmACEBDmACEDmBCAAmmmmmmmmmmmmmDEEmABCEmDABCEmDAAmCmmmmmmmmmmmEAECDBAECDBEAAmCDAmmmmmmmmmmAEmmmmmmmDmEmmmmmm"
noncomputable def fC09109a : Tr × Tr := (tieT% scC09 5 1 "m", tieT% scC09 5 2 "BmBmm")
noncomputable def fC09109b : Tr × Tr := (tieT% scC09 5 3 "m", tieT% scC09 5 4 "m")
noncomputable def fC09109c : Tr × Tr := (tieT% scC09 5 5 "m", tieT% scC09 5 6 "m")
noncomputable def fC09109d : Tr × Tr := (tieT% scC09 5 7 "m", tieT% scC09 5 8 "m")
noncomputable def fC09109e : Tr × Tr := (tieT% scC09 5 9 "m", tieT% scC09 5 10 "m")
theorem rC09109 : qC09109.run scC09 [] aC09109 [fC09109a, fC09109b, fC09109c, fC09109d, fC09109e] = true := by decide +kernel

noncomputable def tC090 : Tr := srch% scC09 nC090 "0t10m1tt0mtm0m1tm01tm10tm10utm0tmm0tmtmmmmmutm0tmm0tmtmmmmm0mutm0tmm0tmtmmmmmt10utm0tmm0mmmmutm0tmmmmmm01utm0tmm0tmtmmmmmutm0tmm0tmtmmmmmutm0tmm0tmtmmmmm0mtm10mutm0tmm0tmtmmmmmmm1t10tm0m1utm0tmmtm00mmmmmmt0m1utm0tmmtm00mmmmmm01utm0tmmtm00mmmmmutm0tmmmmm1utm0tmmtm0tmmmmmutm0tmmtm00mmmmmmutm0tmm0tmtmmmmmtmtm0m110utm0tmm0mmmmutm0tmmmmmmmm0m1t00m11tt01t0mutm0tmm0tmtmmmmm0mutm0tmm0tmtmmmmmmt01utm0tmm0tmtmmmmmm1utm0tmm0tmtmmmmmutm0tmm0tmtmmmmm01utm0tmm0tmtmmmmmmutm0tmm0tmtmmmmm0t0m1utm0tmm0tmtmmmmmmmt01utm0tmm0tmtmmmmmm1utm0tmm0tmtmmmmmutm0tmm0tmtmmmmm10utm0m0tmmmmmutm0m0tmmmmmmt0m0m1tutm0m0tmmmmmmmmmmt01utm0tmm0tmtmmmmmt10m0m1tutm0tmm0tmtmmmmmutm0tmm0tmtmmmmmmmmutm0tmm0tmtmmmmm01tt1utm0m0tmmmmm0m10utm0m0tmmmmmutm0m0tmmmmm0mutm0m0tmmmmm0m10m1ut0mm0m0tmmmmmmmt1010ut0mm0m0tmmmmmut0mm0m0tmmmmmm01ut0mm0m0tmmmmmut0mm0m0tmmmmmut0mm0m0tmmmmm0m10mut0mm0m0tmmmmmm1010ut0mm0m0tmmmmmut0mm0m0tmmmmmmut0mm0m0tmmmmm0m10mut0mm0m0tmmmmmmm1t01tutm0m0tmmmmm01ut0mm0m0tmmmmmut0mm0m0tmmmmm1utm0m0tmmmmmut0mm0m0tmmmmmtutm0m0tmmmmmm1tutm0m0tmmmmmutm0m0tmmmmmtutm0m0tmmmmm10utm0m0tmmmmmutm0m0tmmmmm0mutm0m0tmmmmmut0mm0m0tmmmmm1tt00m1utm0m0tmmmmmm01utm0m0tmmmmmutm0m0tmmmmmutm0m0tmmmmmm0mt10ut0mm0m0tmmmmmut0mm0m0tmmmmmm10ut0mm0m0tmmmmmut0mm0m0tmmmmmmm0mt0110t10mtut0mm0m0tmmmmmut0mm0m0tmmmmmmmtt01ut0mm0m0tmmmmmut0mm0m0tmmmmmut0mm0m0tmmmmm01ut0mm0m0tmmmmmm1ut0mm0m0tmmmmmut0mm0m0tmmmmmt01ut0mm0m0tmmmmmm1ut0mm0m0tmmmmmut0mm0m0tmmmmm10ut0mm0m0tmmmmmut0mm0m0tmmmmmmmm1ut0mm0m0ttmmmmmm0mt1t0m1ut0mm0m0tmmmmmmmmm100mt10m1tut0mm0m0tmmmmmut0mm0m0ttmmmmmmmmmt01t01ut0mm0m0ttmmmmmmut0mm0m0tmmmmmut0mm0m0ttmmmmmm01ut0mm0m0ttmmmmmmm1ut0mm0m0ttmmmmmmut0mm0m0ttmmmmmmmut0mm0m0ttmmmmmm01t01ut0mmummmmmm1ut0mm0m0ttmmmmmmut0mm0m0ttmmmmmm10ut0mmummmmmut0mmummmmmmm1ut0mm0m0ttmmmmmmt10mut0mm0m0ttmmmmmmmmmmt0m0mt10m11tt00m1tut0mmummmmmut0mm0mt0mmtmmmmmt01ut0mmummmmmut0mmummmmmut0mm0m0ttmmmmmm01ut0mm0mt0mmtmmmmm1ut0mm0mt0mmtmmmmut0mm0mt0mmtmmmm0m1t0ut0mm0mt0mmmmmut0mm0mt0mmmmm0ut0mmt0m0mm0mmmmut0mmt0m0mm0mmmmmt0mt0m1ut0mmt0m0mm0mmmmmmmmmmmmmmmtt11utm0ttmmmt0tm0mmmt0mmmmm01tmt0m0mt10m1tt10utm0tmmtm0mmmmutm0tmmtm0mmmmm10utm0tmmtm0tmmmmmutm0tmm0tmtmmmmmm0m1tutm0tmm0tmtmmmmmutm0m0tmmmmmmmmmmmttm1tm1tm1tm1mmm0mtm1mm0mtm1mmt1t1tutm0tmm0tmtmmmmm1t1utm0tmm0tmtmmmmm0utm0tmm0tmtmmmmmutm0tmm0tmtmmmmm1utm0m0tmmmmm0mutm0m0tmmmmm0mt1utm0tmm0tmtmmmmm0mutm0tmm0tmtmmmmm1utm0m0tmmmmmm0mt11tmutm0tmmmmmmtmm1t1mmmm1tt11utm0m0tmmmmm0mutm0m0tmmmmm0m1mmm11mmm0m1mm0m1t1mmmm11t1mmmm0mt1mmm0t0m1mmmt011mmmm11tt1mmmmmm11tt11tut0mm0mt0mmmmmt1t1ut0mmt0m0mm0mmmm0mut0mmt0m0mm0mmmm1ut0tmmmt0m0mmmmm0mut0tmmmt0m0mmmmm0m1tut0mmt0m0mm0mmmmmm11tut0tmmmt0m0mmmmmmm0mt1mmm0tt10mt0m1ut0mmummmmmmmmmmtt1t1ut0mm0m0ttmmmmmm0mut0mm0m0ttmmmmmm1ut0mm0mt0mmtmmmm0mut0mm0mt0mmtmmmm0m1tut0mm0m0ttmmmmmmmm11tut0mm0mt0mmmmmmm0mt1mmm1tt1mmmmm0m1t0mmmm1t11tt1mmmmm0mt1mmm1t1mmmm0mt1mmm1t1mmmm0m0tt1t1mmmmmmm0m1tt1mmmmmt11t1mmmmmm"
theorem cC090 : scC09.run [] [] tC090 nC090 = true := by decide +kernel

noncomputable def tC091 : Tr := srch% scC09 nC091 "rtrttttmtmmtt1mm1mm1tm3t1mmmtm1mm0tmt2mm0m3mmtmtm3mmtt1tmm0tmmtt2m1mm3m1m0mmttt2m1m0mm2mmmm1t3mm3m2mm0t0mm3mmtmtmmt1t3mm3mm0t2mm3mmt3m1mm3m1mm1t23mmm1m0mm0t2mm3m1mmt3mm3m1mmttt1t3mmm0m3tmtmmt02m1mmm2m1m0mtm1mmt1m0mt2m1m0m1mmm1m0mmt13m1mm0tmmtmm13mm0tmmt3mm3m1mmtt1tmm0tmmt3mm3mm1m0m2mm1ttmmmt0mt3mm3mm0m3m1mmttttmtm01tm3m21mmmtm0tmm3mmtm3m012mmmmtt1m0mt3t2m0mmm1t232m0mmm0m3m2mmm0t0tmm3tmm12tmtmmtmmmmt3tm3m2mm2tm32mmm01tm3m1m2mmtm3mmtm3m1mm3t2m1m0mt2mmmm1t230mtmtmmm0m3t0mmm2tmtmmt3mmmm0t0m3tmttmmm1t23mmmtt23mmmmmmmt3t3mm3tmm2m01tmmmtm3m1mm12tm32m1mtm032mmmm1mmt3mm31tmm0mtm31mm2m1mm021mtmmtm1mmtm2m31mm2m1mm0tm3m120mtm10mmmmmt3mm3tmt3mm3m1mm1tm2m13mm3m2mmtm0m3m2m1mm3tt3m2m0m3m2tmm1m0tmmt3m2mm3m2m0tmmtm2m1mmmm2tt32m1m0m3t1m0mm1m0m3tm2m0m2m0mmm2m1mm2m0mmtt2m3m1m0mmmmm0tt130m231m0tmmt1m0mm1m0tmm3tm0m3m2mm2tm30mmmtm3m21mmm1tmm0mtm32mtm0m30mmmm1m0tmmt3m2mm1m30mtm3m21mmm2tm0m30mmm0mtm3m21mmm21m0m31tmm2m0mtm32mtm0m30mmmm2m1mm0m31m0tmmt3m2mm1m230mtm3m21mmmtm0m30mmm0mtm3m21mmm0t2m1mmm2tm32mtm0m30mmmmt3m2mm1m30mtm3m21mmm2tm0m30mmm0mtm3m21mmm30mt23m0m3mmm30m0mtm30m3m2mm1230m2m1mmm3m20m1mmmm120m30tmm2m1tm30m2m1mmmm0mtmm0m0m1tm33m20m1mmm230m2m1mmm3m20m1mmmmm10m232tmm1t0m3mm0m30tmm21mtmm1tm30m2m1mmmm0m1m2mtmm0mtmtm3m2mm0m2mtm1m31mmm1t3m0m23mmm30m0m1tm33m20m1mmm230m2m1mmm3m20m1mmmm20m320m1mtmm0m1tm30m2m1mmmm2m0m1mtmm0m0m1tm33m20m1mmm230m2m1mmm3m20m1mmmm3m20mtm3m21mmmmmtt131m0mmm0m3m2m1mmmmmrmttt0mq0;mmmmttt2mt0mt2m0mt2mmmm0mm3m0mmmmmtmmttt1mm1mm1tm2mm0tm0mmmt01tm3mmt3mm2mmt3mm3m1mm1t3mm2mm0t0mm3mmt1mm3m1mmttt01mmt2m1mm3m0ttmmmmt01mmt2m0mmm1m0mm1ttmmtmmt0mm0mt3mm3mmtt1m0mt3mmm1m0mmt1m0mm1m0mmtttmt0mmt0tmmm0mmttt0m1mm0mm0tmmmt0t1mmmtmm0tm2mmtmmttt0mm0mmt0mm0mmt0mm0mmttt0mt2mmm0mmt0mmmtt0mmmtmmrtttttmtm0t13m1mmmt12mmmmt3m0mm3tm3m2m1mm2tmm1tm31mm2m1mm0mtm3m2mtm1mmttt0m3m0ttmmmt3t3m2m1mtmmm2t30mmmm1t31mtmm1m2mtmmm0t3mtm2mmmt3tmtm3m2m1mm0tm12mtm31mm2m1mmmtmtm3m2m0mm3t3m2tmm1m0tmmt3m0mm3m2tmmt0mm1m0tmm3m2mtm1m0m1mmttt3m1m0m2m1m0m2m0m2m1mmmmm2t32m1tmm0mtm3tm2m1m0m2m0mmmmttt32m1m0m30m32m1m0m2m1mmm2m0mm2m1mmmmm1t0t13m2mm3mmm3t0mm31mtm0tmm0tm3m1mmtm31mm2m3mm2tm1m0m30mmm1mtm0tmm3tm1m0m3mm21mmtm1m0m3mm2tm32mtm1m0m30mmmmt0mm31mtm0tmm3tm1m0m3mm1tmmtm2m0m3mm12tmmm0tmt2mmmt2mm230mmm3tm1m0m3mm21mmtm1m0m3mmttt31m0m1m30m1m0m31m3m2mm231mmm3m21mmm20m32m1m0m31mmmm0m1m30m3m21mmm20m31mmm0m3m21mmm21m0m30m2m32m1m0m31mmmm2m0mm1m0m1m230m1m30m3m21mmm20m31mmm0m3m21mmm0m32m1m0m31mmmm0m1m30m3m21mmm20m31mmm0m3m21mmmmmm0t0tmm3tmtm30m3mm0m2m13mmmtm2m1tm30m13mmm2m0m13mmmmttt30m30m0m30m3m2mm2m13m2mmm2m0m130m13m2mmm2m0m13m2mmmm12m0m30m130m13m2mmm2m0m13m0m2mmmm2m0m130m13m2mmm2m10m3m2mmmmmmmmt3t3m2mm3tm3tm3mm2mtm13mm0m3mm2tm32m1mmm1tm3tm13mm0m3mmt2mm21mm13mm0m3mmtm03mm3tm3mmt2mm2m13mm0m3mm2tm3tm2m10mm0m32m1mmmm01t3m2mm31tm3tm13mm0m3mm1tm2m3mmtm0m2m3mmtm03mm3tm13mm0m3mm1tm2m3mmtm0m2m3mm12tm32m1mmmtmt3m2mm313mm0m3mm21mm13mm0m3mm0tm2m3mm2tm32m1mmmtm3tm13mm0m3mmt2mm21mm13mm0m3mmtmtm30m3mm2m10m3mmmt3m2mm3tm3tm3mm0tm2m13mmmtm3mm02tm32m1mmmtm13tm013mmm3mm21mmtm013mmm3mm3mmtm3tm3mmt2mm2m13mm0m3mmrmttt0mq1;mmmmtt3m2mt1m0m3m2mrmttt0mq1;mmmmt1mt0m2mmmmmm1mmmtm0mmtt01tmmmm01t2mmt3mmmt0mmt0mmmtmmtt01mmt3mm3mm013mmmt3mmm1t3mmm0t3mmmt3m0mm2m0mmttt01mmt2tmm1m0mm2m1m0m2mm01tmmmmt01tmmm3mm01mmt3mm3mmtt01mmtmm01mmm01mmmttt01mmtmm1m0mmt1m0mm0mmtt0mm0mmt1mmmtttttmt0mtm3mmt10mm0m2m1m0mm1t1m0m3m2mmm0t3mmm3t3mm2m1m0mmt2m013mmm02mmm232m1m0mmm10tmm3m2mm00m3mm3tm2m1mmt12mm0m3m0mm2m11m3m0mm03mm23mm1m0mtm3m2mmttt1m0m3tmmrttttt0q2;q3;0m1mm0m0mmmmmmmt1m0mtt3mmmm1mmt1mmmt1m0mm1m0mmttt1m0mm1mmt1mm1mmtt1mm1mm1tmm0mmttt1m0mm01mmmt1m0mm1m0mtmmtt1m0mtmm1m0mm1mtmmttt1mtmm1mmt1mm1mmtt1mm1mmt1mmmttttttttt0q4;q5;0m2mmmmmmtmtmmtt0mm0mmt0tmmtmm0mmtttmmtmmtmmtttmmmmrttttmttmtm0m2mmttmmmttt0mmm0mtmmt0tmmtmm0mt2mmmttt0mm0mmt0mmmttmmmtttmmmmttttttmmmttmmmtttmmtmmttmm0mmttt0mm0mmtmmttmmmtttmmmmtttttmttmmmttttmmmmtmmtttmmtmmtmmttmmmtmm"
theorem cC091 : scC09.run [] [qC091, qC092, qC093, qC094, qC096, qC097] tC091 nC091 = true := by decide +kernel

noncomputable def tC092 : Tr := srch% scC09 nC092 "rrttttmttm42mmmt24mm41m0mtmmm24tmm3mm14m4mm04mm4m4mmttt42m0mm2m0m0tmmm4t2m1m0mm2mm2m1m0mm042mm1mmmt42m1mm2m1mm424mm1m0mm2m1mmtt42t4mmm1tmm0tmmm2tmm1tmm0tmmtmm42t4m3mm42mm1mm1t4mm1m4mm0ttmm0mmt4mm4m3mm2tt2mm34mmm42mm2mm1t4mm3m4mm0t0mm43mmmtm3mmt24t342mmmm34mmmt43mmm4mm14t4mm4m3mmt4mm4mm40t4mm4mmtt4m3mm4m3mm4m3m1mm0tm4mmt3m2mm42m1mm3m2mm24t340mmmm2mmt43mm2mm3m4mm14t4m3mm4m3mmt1mm41mmm40t4m3mm0mmt4m3mm4m2mm0t4mm4mmtt3mm43mmm43mmmttt42tmm1tmm0tmmt4mm4m3mm2tmm1tmm0mt43mmm4mm42t4mm3mm1tm4mmt0mtt4mmmm0mm2t4mm4mm1tmmt0mtt4mmmm0mm4t12t4mm4mmtm4mm0tmm4m3mm2t4mm4mm1t4mm4mm0tmmt4m3mm4m3mmt2t3mm4mm1tmm0tmmtm4mm2t4mm43mmm1tmm04mm43mmtmmt42tt4mmm4mmt1m0mt4mm4mm01mmt4mmm2t4mm4mm1tmm0tmmt4tmmtmm4tmmtmmt42m1m0mtt4mmmm2m1m0mtt4mmmm424mm1m0mm12mm0mmttttmt2mm0124mtm34mmmm4mtm3mmmttt42m1mm2m1m0m0tmmmt1m40mm0mt4mmm40mm2m1m0mmt40mm2m1mm42mm2m1mmt42m1mm2m0mm42m1m0mm2m1mmtt42tmm1tmm0mm02tmm1mmm42tm3mm1tmm0mm2t2mm32mmm1tmm0tm3mmtmmt24tm4mmtmm41tmm0mtm4mm1m0mt4m3mm3m0mm42t3mm4mm1tmm0tmmtmm2tm4mm1tm4mm0mmttt412tmmtmm0tmmtmm2tmm1tmm0mtmm402tm1mm1tmmtmmtmm2tmm1mt0mm0mm4t2tmm1m0mtm4mm2tmm01mm4m3mm2tm3mm1tmmt0mtmm0m43mmmt42tmmt1m0mtmm1m0mtmmt2m1m0m4mm2m1m0m4mm4t2m1m0mt4mmm2m1m0mmt2m01mmtmm2m1m0mmttttttt3tm1mmt0mmm3mmmmtmmt1tm3mmtm3mm3t1m0mm1mm1m0mmtt3t123mmm0mm1mm1tmm0tmmm31tm3mm0mm1m0mmt31tmm0tmmtmm1tmm0mm31t3mmm0tmtmmm1tmm0mmttt31m0mm1m0mm31m0mm01mmmt31m0mm1m0mm31mm1mmt31tmmt0mmm1tmm0mm31m0mm1mmrttttmt2mm124mtm34mmmm04mmmttt42m0mm2m0m1mmt0m4mt4mmm41m0mm2m0mmt41mm2m0mm40mm2m0mmt42m0mm2m1mm42m01mmm2m0mmtt40t2mm2m1mmm12tmmm0mm42tm3mm01tmmtmmm2t2mm32mmm01tmmtmmtmmt042tm4mm1tmmm2tmm1mm4tm4mmt4m3mm2m4mm42t3mm4mm01tmmtmmtmm2tm4mm01tm4mmtmmmttt42tmm01tmmmtmm2tmm01tmmmtmm412tm0mmtmm0mtmm2tmm01mmtmm4t2tmm01mmtm4mm2tmm1m0m4m3mm2tm3mm0t1mm1mmttmm40mmmt42tmmt01mmtmm01mmtmmt2m01mm4mm2m01mm4mm4t2m0mt4mmm2m01mmmt2m1m0mtmm12mm0mmttttttmmmmt2mm2tm4mm4m014mmmmtt24mm4t1m0mmtt1m0mmm1mm1m0mtmm24mtmm4m1mmt24mm1m40mtmm0mm42tmm1m0mm2m1m0mmttt24mm41m0mm1m0mm242mmm41m0mtmm1m0mtmm4t2m1m0mtmm12mm0mm2tmmt1m0mm1m0mmt412tmmm0mm2tmm1m0mm402m1mmtmm2m1mt0mm0mmttttmt3tmmm3mmtt1mm31m0tmmm01mmmt3t1mmm1mm1mmtt3t1m0mm1m0mmt1mm1mm31tmm0tmmtmm1tmm0tmmmt301tmmmm1mm31m0mm1m0mmttt31m0mm1m0mm31m0mm1m0mmt301mmm1mm31mm1mmt31mtmmt1mm1mm31mm1mmttttmt2t0tm20m1mmmmt0201tmt20m2mmmmtmtmm120t2mmt201mmm0mmmtmtmmtmtmm0tmtmmm10mm0tmtmm02tmtmmmm1mm0t0mmmmtm0tmmmt2mm0mmtt02tm2mmm2mm20mtmmtmmt20tmmm0mm20tmm2mm021mmmmttt20t1mmmtt2mmmm0tt2mmmmtmm202mm2mm0mm2t02mm2m1mm0m2mm0t1mmmtmmt20t2mm1mmtmm0tmmtmm20tm2mmtmm0tmmmttt20tmmtmm0tmmm20mm0mmt20mm0mm20mm0mmt2t0mmmtmm20mm0mm"
theorem cC092 : scC09.run [] [] tC092 nC092 = true := by decide +kernel

noncomputable def tC093 : Tr := srch% scC09 nC093 "rrrtttttmmtm53mm0mmtt5tt0mm3mm2mmtm3mm53m02mmm3m2mmt53m020mm1mmm3tmm2m1m0mm513m2mm0mm3m2m1m0mmtt5t23mm1m0mm3m2m1m0mmt3m2m1mm3m2m1m0mm3t5tmmm5mm2t5mm5mm0t51mm1mm5mm5mtm5mmt53tm5mm2tmm01tmmtmmm3tm5mm2tmm1tmm0mm523tm5mmtmm1tmm0tmmtmm3t5mmm2tmm1tmm0tmmtmmttt53t5mmt4mmm2tmm01tmtmmmt5mmm3t4mmm2tmtmm15mm0tmmtmm523mm1m0mtmm3m02m1mmt5mm5mmt53tmm2tmm1m0mtmm03tmm2m1mmm535mm2m1m0m5mm035mm2m1mmmtt53tmm2tmm01mmtmm3m2m1m0mtmm503m2m1mm5mm3m12mm0mm5t3m2m1m0mm3m12mm0mmt23mm1m0mm3m12mm0mmttttttttmmmmmt5mm5mmtt53mm0mm053mm3m2mmm53tmm2tmm1tmmtmm0t3m2m1mm3mmtm1mmtt5t03m2mmm3m2m1mmt13mmm2m1mm52tt3mmmm1tmmtm0mm0t3m1mm2mmmt53tmm12tmmm0mm03m2m1mmm53tmm2m1m0mtmm03m2m1mmmttt53tmm2m1m0mtmm3tmm2m1m0mm523mm1m0mm3m2m0m5mmt53m2m1m0mtmm3m2m1m0mm53m12mm0mm23mm1m0mmtt53m2m1m0mm3m2m1m0mm53m2m1m0mm3m2m1m0mm5t13mm0mm23mm1m0mmt3m2m1m0mm3m2m1m0mmttttmtt4m2mmt2m1mmm4tm2mm2mtmmtt42m1mm02mmm4t2mm2mm2mmt42m1mm2mm42m1mm2m1mmtt42tmm1tmmtm0mmt1mm2m1mmt42m1m0mm2m1mm42m1mm2m1mmt42m1m0mm2m1m0mm412mm0mm2m1m0mmttt402m1mmm2m01mmm42m1m0mm2m1mmt42m1mm2m0mm401mmm02mmmt4t1mm2m0mmt2m1mm2m1mm42m1m0mm2m1mmttttmt4mtm02mmm42tmm1tmmm0tt2mmmmtmttmmmttt41mm0mm4m0mm402mmm02mmm42tmmt0tmmm01mmmt2m1mmt1mm2m1mmtt42tmtmm1tmtmm0mtmmt2tmm1m0mm0t2m1mm2mmtmmt412mm0mm02mmm42m1m0mm2m1mmt42t4mmm1tmm0tmmtmm2tmm1tmm0tmmtmm42tmm1tmm0mt4mmmt2m01mm4mm2m01mmmttt402tmm1mmtmm2m1m0mtmm4t2m0mm2m1m0mm2m1m0mtmmt42m1m0mtmm2m1m0m4mm42m1m0mm2m1m0mtmmtt42m1m0mm2m1m0mm42m1m0mm2m0mm4t2m1m0mm2m1m0mmt2m1m0mm2m0mmttttttmmmmtt31mmm31mmm3t1mmt1m0mm1mmt0mm1mmtt31tmm0mm1mm31tmm0mm1mmt3t1m0mm1mm1mm31m0mm01mmmttt31m0mm01mmm31mm1mm3t1mm1mmt1mm1mmt3t1mm0mm1mm31mm1mmrttttmt4mtm1mm42tmm0ttmmmm1tt2mmmmt0mmtt0mmmmttt40mm1mm4m1mm41mm1mm42tmmt1m0mm1m0mmt2m0mmt2m0mm2m0mmtt42tmtmm0t1mmt1mmmtmmt2tmm01mmm1t2mmm0tmmtmmt402mmm1m0mm42m01mmm2m0mmt42t4mmm0t1mm1mmtmm2tmm0tmmtmm402tmm1tmmmt4mmmt2m1m0m4mm2m1m0mmttt412tmmm0mtmm2m01mmtmm4t2m1m0mm2m01mmm2m01mmtmmt42m01mmtmm2m01mm4mm42m01mmm2m01mmtmmtt42m0mm2m0mm42m0mm2m1m0mm4t2m0mm2m0mmt2m0mm2m1mmttttmmtttmm41mm1mm2ttmmmt41m0mm0mmt4t1m0mmm0mm41mmmttt41m0mm12mm0mm42mm2m1m0mmt42m1mm1m0mm42m1mm2m1mmt42tmm1m0mm2tmm1m0mm42m01mmmt2m01mmm2m1m0mmttt42m1m0mm1m0mtmmt42m1m0mm1m0mm42m0mm2m1mm4t2m1m0mm2m1m0mmt2m1m0mm2m1m0mmtt42m1m0mm2m1m0mm42m1mm2m0mm4t2m1mm2m1mmt2m1mm2m1mmtttttmmttmmmtt31mmm31mmmt30mmm31mmtmmtt3t1mm1m0mm1tmmtmm31mtmm1mmt31m0mm1mm31mtmmt1mmmttt31mm1mm31mm1mmt31mm1mm31mmmt3tmmtmm31mm1mmttttmtt20m2t1mmmmmm2mmtt20tmmtmm0mm20tmmmmt20tmm2mm02mmm20mm0mmtt2t0tmm2mm0tmmtmmt0mmt0mmm2t0mm02mmm0tmtmmtmmt20tmmm0mm20mm0mmttt20mm0mm20mmmt2mm2mmt2tmmm2mm"
theorem cC093 : scC09.run [] [] tC093 nC093 = true := by decide +kernel

noncomputable def tC094 : Tr := srch% scC09 nC094 "urp0;rrttttmt4mtm2mm41tmm0tmmm2ttmmm1tmmt0mmtt0mmmmttt41mm2mm4m2mm42m1mm2mm41ttmmmt0mm0mmt1tmmmt1m0mm1mmtt41t2mmt2mmmt0mm0mmt12tmmm0mm2tmm1tmm0tmmtmmt41m0mm2m1m0mm412mm0mm1mmt41t24mmm2mm0tmmtmm1t2mm2mm0mtmm4012tmmtmmmt4mmmt12mm0m4mm12mm0mmttt42tmm1m0mtmm12mm0mtmm4t12mm0mm12mm0mm012mmmtmmt412mm0mtmm12mm0m4mm412mm0mm12mm0mtmmtt412mm0mm12mm0mm41m0mm1m0mm4t1m0mm1m0mmt1m0mm1mmttttmmtttmm40mm2mm1tt42mmmm4mmt40mm0mmt40mm0mmmttt42m1m0mm2m0mm41mm1tmm0mmt41mm2m0mm41mm1mmt412tmmm0mm12tmmm0mm412mm0mmt12mm0mm12mm0mmttt412mm0mm2m1m0mtmmt41m0mm2m0mm41mm1mm4t12mm0mm12mm0mmt1m0mm1m0mmtt41m0mm1m0mm41mm1mm4t1mm1mmt1mm1mmtttttmmttmmmtt30mmm30mmmt31mmm301mmmtmmtt3t0mm01mmm0tm1mmm301mmm0mmt301mmm01mmm301mmmt0mmmttt30mm0mm30mm0mmt30mm0mm30mmmt3tmmtmm30mm0mmttttmtt3mm1m03mm3mmt1m30m3m0tmmm0m32mmt2mmm31mmmtt3tmmm31mm1mmt31mm1mm31m0mm1mmttt31tmm03mmm1m0mm31m0mtmm1m0m32mmmt31m0mm1m0mm31m0mm01tmmmmt31m0mtmm1m0mt3mmt3mmm31m0mm1m0mmttt31m0mm1m0mtmm31m0mm1m0mmt3t1m0mm1mm1m0mm31m0mm1m0mmtt31m0mm1m0mm31mm1mm3t1mm0mmt1mm1mmttttttmmmtmmtt2m0tmmm2mmt20mm0mm2mmtt20mm0tmmm20tmmm0tmmmt2m0mm2mmttt2m0mm2mmt2mm2mmt2mm2mmrtttttmtm2mtm0mmtt0mmm2tmmmttt0m2mm20mmm20mmt0mm0mmt20mtmm0mtmm20mm0mmttt20mm0m2mm20mm0mm2t0mm0mmt0mm0mtmmt2t0mm0mmt0mm0mm20mm0mmttt20mm0mm20mm0mmt20mmm2mmt2tmmm2mmtttttmmtmmtt2tmmtmm20mm0mmt20mm0mm2mmttt20mm0mm20mm0mm20mtmmt0mm0mmt20mm0mm20mmmttt2mm2mmt2mm2mmt2mm2mmtttttttz1mzmt1tmmmmtmtmmtt1mmmt1mmmtt1mm1mmtmmtttmmmmttttmtt1mtm1mm1tmmtm1mtmmtt1mm1mm1mmtt1tm10mmmm11t0tmmt10m1tm0mtmmmmm0mt10mmmtt1mmm1mmtm0mmtm10mmmt1tt10mmmm1m0mmtm10mmm11tmm0mmt10tm1m0mmm0mm01mtmmmttt110tmmtmt10mmmt1mmmtm0mmt01mmmt0mmm110t1mm10mm0mmtm10tm1mmmmt0mmm1tmmmt101tt1t0m1mm0m10mmmm0tmm11mt0mmmt10mmm1m0mm0mmt10mmm0m1tmmm1tt1mm101m0tmmmm01mmmt01m1mttmmmmmtm10tmmm0mmt1mm10mmm11t0mmm0mt1mtmmt1mmm10mtmtmmtmmt1t1mm1mmtm1tmmm1t1mmmt1mm1mmttt1tm1mmt1mm1mm1tmmtmmt1mtmm1mmt1mm1mmtttutttzmmmtmtm1mtmmttmt0mt0mtm0mtm0mt0mtm0mtm0mtm0mummm0tm0tm0mtm0mummmt0mt0mummm0ummmummmummmuzmm0tm0tm0m0tmtm0tm0mtm0mummmt0mtm0ummmummmummmttm0mtm0mtm0mummmuzmmuzmmuzmttt0muzmmmmmutzmmt0t0m0mt0mtm0mtm0mtm0tm0mummmummm0tm0tm0mtmmt0mt0mtm0mummm0tm0ummmummmummmtt00m0mummm00ummmummm0ummmummmmmuzmmm0tuzmmtmmuzmmmttt0mt0mttmmmmmm0tmtmt0m0mm0mmmtutttm1mmm1ttmmtm101tm0t10mmmtttt10mmmmmmm10mmmmmmmttmmt1tmmt1m0tm1tmm0mtmmm1m0mm11mmmtu1tm10mmmtmmtm1tm1m0t1m0tmmmmmt10mmm10t10m1mmm1mmt10mm0mtmmmmut1mmt11mmmmt1tm1mtm01mmm1tm0mtmmmt11t0mmm0mt10tmmm0mtmm1mmmmt0tmmmm0t0t0t0mtmmt0m0tmmm00mmm0tmtm000mmmmm0t0ummmt0mm0u0mmmmtm000ttu0mmmmmmmmm0ummmtm0tmmmtmmm0t00t0ummmmtummmmtmmmttmmm0t0mmmmt0mt0t0tmmmmmmmt00ust0tmmtt0mm01tmt210mtmmmmmm1tm20tmtmmmmtm20mtm1mmmt0mt0t1t21m0m21mmmmmmm221ttm1mmtt1mmmm0mtmt1mm12t1mmmm0m21mmm1tmtmmmtm1mmtt0mt21m20m21m0m1mm1mmm1mmm0mmmmt0mm0mmtm0mtmmmtmtmmmt0t00ttm00tmmmmt0tmtm0t0mmummmtm0ummmmmttummmmmmmtmmmmtmm00tmtm00mtmtm0m0mttm0m0mmt0mt0mmummmummmmm0tmmmtt0t0tut0mm0tmmmtm0tmm1mmm0tt0mm0tmm0mm00mmmtmtm0mmt0mtmm0ttm0mmmtmm00t0ttmmmmt0ttmmtmm0tmmm0um0mmmtm0ttm0t0tm0um0mmmmm0um0mmmtm0um0mmmmmum0mmmtm00tmt0um0mmmmt0um0mmmmum0mmmmmttmmtmmttm0m0mm0tmmmt0t0tmmmu0ttmmmt1m0mmt1m0m1mmmtmtmmmtmtmmt0t0m0tt0t0t0mt0mutt0mmmmmmmmtutt0mmmmmm0mt0utmmmmutmmmm0mutmmmmmutmmmm0mt0mt0mt0mutmmmmmmmm0t0ttm00ttmutmmmmtutmmmmutmmmmmmt0tt0utmmmmm0utmmmmutmmmmt0mutmmmmmmmmmttmmmmt000t0t0tmmmmmmmmmm0mm0t0ut0mm0tmmtm1mmtt0mm0mm0ttmmmtmmmt0mmtm0mmut10mt1mmt1mmm0mm10mmmt1t0mmt0mmm0mmm0mmttm0mm0tmmtmtmmt0t0tmmm0t0tm0mmm0mm0tmmmtmm0tt0mmm0mmtmmttt0tmmtmm0tmmm0tmmmt0mmm"
theorem cC094 : scC09.run [nC093] [] tC094 nC094 = true := by decide +kernel

end AK
