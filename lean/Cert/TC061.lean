import Cert.TC060

/-! # The search tree of box C06, part 1, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

noncomputable def aC060 : Tr := tieT% scC06 3 0 "AmBmBCmCABCABCBAAmAmmmAmmmmmmmmmm"
noncomputable def fC060a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "m")
noncomputable def fC060b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC060c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC060 : qC060.run scC06 [] aC060 [fC060a, fC060b, fC060c] = true := by decide +kernel

noncomputable def aC061 : Tr := tieT% scC06 3 0 "AmBmBCmCABCABCBAAmAmmmAmmmmmmmmmm"
noncomputable def fC061a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "m")
noncomputable def fC061b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC061c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC061 : qC061.run scC06 [] aC061 [fC061a, fC061b, fC061c] = true := by decide +kernel

noncomputable def aC062 : Tr := tieT% scC06 3 0 "AmBmBCmCABCABCBAAmAmmmAmAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC062a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "BmBmm")
noncomputable def fC062b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC062c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC062 : qC062.run scC06 [] aC062 [fC062a, fC062b, fC062c] = true := by decide +kernel

noncomputable def aC063 : Tr := tieT% scC06 3 0 "AmBmBCmCABCABCBAAmAmmmAmAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC063a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "BmBmm")
noncomputable def fC063b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC063c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC063 : qC063.run scC06 [] aC063 [fC063a, fC063b, fC063c] = true := by decide +kernel

noncomputable def aC064 : Tr := tieT% scC06 2 0 "Amm"
noncomputable def fC064a : Tr × Tr := (tieT% scC06 2 1 "m", tieT% scC06 2 2 "m")
noncomputable def fC064b : Tr × Tr := (tieT% scC06 2 3 "m", tieT% scC06 2 4 "m")
theorem rC064 : qC064.run scC06 [] aC064 [fC064a, fC064b] = true := by decide +kernel

noncomputable def aC065 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC065a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC065 : qC065.run scC06 [] aC065 [fC065a] = true := by decide +kernel

noncomputable def aC066 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC066a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC066 : qC066.run scC06 [] aC066 [fC066a] = true := by decide +kernel

noncomputable def aC067 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC067a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC067 : qC067.run scC06 [] aC067 [fC067a] = true := by decide +kernel

noncomputable def aC068 : Tr := tieT% scC06 1 0 "AmAAsAmAAmmmAAmAmtttA0tttA0q0;m0mq0;Am0mmAmmmm0mtttA0q1;m0mq2;Am0mmAmmmAmmmmmAAmmmmm"
noncomputable def fC068a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC068 : qC068.run scC06 [qC065, qC066, qC067] aC068 [fC068a] = true := by decide +kernel

noncomputable def aC069 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC069a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC069 : qC069.run scC06 [] aC069 [fC069a] = true := by decide +kernel

noncomputable def aC0610 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0610a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0610 : qC0610.run scC06 [] aC0610 [fC0610a] = true := by decide +kernel

noncomputable def aC0611 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0611a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0611 : qC0611.run scC06 [] aC0611 [fC0611a] = true := by decide +kernel

noncomputable def aC0612 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0612a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0612 : qC0612.run scC06 [] aC0612 [fC0612a] = true := by decide +kernel

noncomputable def aC0613 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0613a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0613 : qC0613.run scC06 [] aC0613 [fC0613a] = true := by decide +kernel

noncomputable def aC0614 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0614a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0614 : qC0614.run scC06 [] aC0614 [fC0614a] = true := by decide +kernel

noncomputable def aC0615 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0615a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0615 : qC0615.run scC06 [] aC0615 [fC0615a] = true := by decide +kernel

noncomputable def aC0616 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0616a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0616 : qC0616.run scC06 [] aC0616 [fC0616a] = true := by decide +kernel

noncomputable def aC0617 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0617a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0617 : qC0617.run scC06 [] aC0617 [fC0617a] = true := by decide +kernel

noncomputable def aC0618 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0618a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0618 : qC0618.run scC06 [] aC0618 [fC0618a] = true := by decide +kernel

noncomputable def aC0619 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0619a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0619 : qC0619.run scC06 [] aC0619 [fC0619a] = true := by decide +kernel

noncomputable def aC0620 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0620a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0620 : qC0620.run scC06 [] aC0620 [fC0620a] = true := by decide +kernel

noncomputable def aC0621 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0621a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0621 : qC0621.run scC06 [] aC0621 [fC0621a] = true := by decide +kernel

noncomputable def aC0622 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0622a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0622 : qC0622.run scC06 [] aC0622 [fC0622a] = true := by decide +kernel

noncomputable def aC0623 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0623a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0623 : qC0623.run scC06 [] aC0623 [fC0623a] = true := by decide +kernel

noncomputable def aC0624 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0624a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0624 : qC0624.run scC06 [] aC0624 [fC0624a] = true := by decide +kernel

noncomputable def aC0625 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0625a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0625 : qC0625.run scC06 [] aC0625 [fC0625a] = true := by decide +kernel

noncomputable def aC0626 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0626a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0626 : qC0626.run scC06 [] aC0626 [fC0626a] = true := by decide +kernel

noncomputable def aC0627 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0627a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0627 : qC0627.run scC06 [] aC0627 [fC0627a] = true := by decide +kernel

noncomputable def aC0628 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0628a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0628 : qC0628.run scC06 [] aC0628 [fC0628a] = true := by decide +kernel

noncomputable def aC0629 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0629a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0629 : qC0629.run scC06 [] aC0629 [fC0629a] = true := by decide +kernel

noncomputable def aC0630 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0630a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0630 : qC0630.run scC06 [] aC0630 [fC0630a] = true := by decide +kernel

noncomputable def aC0631 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0631a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0631 : qC0631.run scC06 [] aC0631 [fC0631a] = true := by decide +kernel

noncomputable def aC0632 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0632a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0632 : qC0632.run scC06 [] aC0632 [fC0632a] = true := by decide +kernel

noncomputable def aC0633 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0633a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0633 : qC0633.run scC06 [] aC0633 [fC0633a] = true := by decide +kernel

noncomputable def aC0634 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0634a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0634 : qC0634.run scC06 [] aC0634 [fC0634a] = true := by decide +kernel

noncomputable def aC0635 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0635a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0635 : qC0635.run scC06 [] aC0635 [fC0635a] = true := by decide +kernel

noncomputable def aC0636 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0636a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0636 : qC0636.run scC06 [] aC0636 [fC0636a] = true := by decide +kernel

noncomputable def aC0637 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0637a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0637 : qC0637.run scC06 [] aC0637 [fC0637a] = true := by decide +kernel

noncomputable def aC0638 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0638a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0638 : qC0638.run scC06 [] aC0638 [fC0638a] = true := by decide +kernel

noncomputable def aC0639 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0639a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0639 : qC0639.run scC06 [] aC0639 [fC0639a] = true := by decide +kernel

noncomputable def aC0640 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0640a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0640 : qC0640.run scC06 [] aC0640 [fC0640a] = true := by decide +kernel

noncomputable def aC0641 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0641a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0641 : qC0641.run scC06 [] aC0641 [fC0641a] = true := by decide +kernel

noncomputable def aC0642 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0642a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0642 : qC0642.run scC06 [] aC0642 [fC0642a] = true := by decide +kernel

noncomputable def aC0643 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0643a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0643 : qC0643.run scC06 [] aC0643 [fC0643a] = true := by decide +kernel

noncomputable def aC0644 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0644a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0644 : qC0644.run scC06 [] aC0644 [fC0644a] = true := by decide +kernel

noncomputable def aC0645 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0645a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0645 : qC0645.run scC06 [] aC0645 [fC0645a] = true := by decide +kernel

noncomputable def aC0646 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0646a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0646 : qC0646.run scC06 [] aC0646 [fC0646a] = true := by decide +kernel

noncomputable def aC0647 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0647a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0647 : qC0647.run scC06 [] aC0647 [fC0647a] = true := by decide +kernel

noncomputable def aC0648 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0648a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0648 : qC0648.run scC06 [] aC0648 [fC0648a] = true := by decide +kernel

noncomputable def aC0649 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0649a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0649 : qC0649.run scC06 [] aC0649 [fC0649a] = true := by decide +kernel

noncomputable def aC0650 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0650a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0650 : qC0650.run scC06 [] aC0650 [fC0650a] = true := by decide +kernel

noncomputable def aC0651 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0651a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0651 : qC0651.run scC06 [] aC0651 [fC0651a] = true := by decide +kernel

noncomputable def aC0652 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0652a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0652 : qC0652.run scC06 [] aC0652 [fC0652a] = true := by decide +kernel

noncomputable def aC0653 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0653a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0653 : qC0653.run scC06 [] aC0653 [fC0653a] = true := by decide +kernel

noncomputable def aC0654 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0654a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0654 : qC0654.run scC06 [] aC0654 [fC0654a] = true := by decide +kernel

noncomputable def aC0655 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0655a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0655 : qC0655.run scC06 [] aC0655 [fC0655a] = true := by decide +kernel

noncomputable def aC0656 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0656a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0656 : qC0656.run scC06 [] aC0656 [fC0656a] = true := by decide +kernel

noncomputable def aC0657 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0657a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0657 : qC0657.run scC06 [] aC0657 [fC0657a] = true := by decide +kernel

noncomputable def aC0658 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0658a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0658 : qC0658.run scC06 [] aC0658 [fC0658a] = true := by decide +kernel

noncomputable def aC0659 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0659a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0659 : qC0659.run scC06 [] aC0659 [fC0659a] = true := by decide +kernel

noncomputable def aC0660 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0660a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0660 : qC0660.run scC06 [] aC0660 [fC0660a] = true := by decide +kernel

noncomputable def aC0661 : Tr := tieT% scC06 1 0 "Amm"
noncomputable def fC0661a : Tr × Tr := (tieT% scC06 1 1 "m", tieT% scC06 1 2 "m")
theorem rC0661 : qC0661.run scC06 [] aC0661 [fC0661a] = true := by decide +kernel

noncomputable def aC0662 : Tr := tieT% scC06 3 0 "AmBmBCmCABCACBBAAmAmmmAmAmmmmABmmmmmBmCmAmmmm"
noncomputable def fC0662a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "BmBmm")
noncomputable def fC0662b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC0662c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC0662 : qC0662.run scC06 [] aC0662 [fC0662a, fC0662b, fC0662c] = true := by decide +kernel

noncomputable def aC0663 : Tr := tieT% scC06 2 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC0663a : Tr × Tr := (tieT% scC06 2 1 "m", tieT% scC06 2 2 "m")
noncomputable def fC0663b : Tr × Tr := (tieT% scC06 2 3 "m", tieT% scC06 2 4 "m")
theorem rC0663 : qC0663.run scC06 [] aC0663 [fC0663a, fC0663b] = true := by decide +kernel

noncomputable def aC0664 : Tr := tieT% scC06 3 0 "AmBmBABABBAAmAmmmAmmmmmmm"
noncomputable def fC0664a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "m")
noncomputable def fC0664b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC0664c : Tr × Tr := (tieT% scC06 3 5 "AmBmBABABABAq0;BmtBAAmmmmmmBmBAAmmmmmmmmm", tieT% scC06 3 6 "m")
theorem rC0664 : qC0664.run scC06 [qC0663] aC0664 [fC0664a, fC0664b, fC0664c] = true := by decide +kernel

noncomputable def aC0665 : Tr := tieT% scC06 3 0 "AmCmCBmBABCABCBAAmAmmmAmmmmmmmmmm"
noncomputable def fC0665a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "m")
noncomputable def fC0665b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC0665c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC0665 : qC0665.run scC06 [] aC0665 [fC0665a, fC0665b, fC0665c] = true := by decide +kernel

noncomputable def aC0666 : Tr := tieT% scC06 2 0 "Amm"
noncomputable def fC0666a : Tr × Tr := (tieT% scC06 2 1 "m", tieT% scC06 2 2 "m")
noncomputable def fC0666b : Tr × Tr := (tieT% scC06 2 3 "m", tieT% scC06 2 4 "m")
theorem rC0666 : qC0666.run scC06 [] aC0666 [fC0666a, fC0666b] = true := by decide +kernel

noncomputable def aC0667 : Tr := tieT% scC06 2 0 "Amm"
noncomputable def fC0667a : Tr × Tr := (tieT% scC06 2 1 "m", tieT% scC06 2 2 "m")
noncomputable def fC0667b : Tr × Tr := (tieT% scC06 2 3 "m", tieT% scC06 2 4 "m")
theorem rC0667 : qC0667.run scC06 [] aC0667 [fC0667a, fC0667b] = true := by decide +kernel

noncomputable def aC0668 : Tr := tieT% scC06 3 0 "AmBmBCmCABCABCCAAmAmmmAmmmmmmmmmm"
noncomputable def fC0668a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "m")
noncomputable def fC0668b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC0668c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC0668 : qC0668.run scC06 [] aC0668 [fC0668a, fC0668b, fC0668c] = true := by decide +kernel

noncomputable def aC0669 : Tr := tieT% scC06 3 0 "AmBmBCmCABCABCBAAmAmmmAmmmmmmmmmm"
noncomputable def fC0669a : Tr × Tr := (tieT% scC06 3 1 "m", tieT% scC06 3 2 "m")
noncomputable def fC0669b : Tr × Tr := (tieT% scC06 3 3 "m", tieT% scC06 3 4 "m")
noncomputable def fC0669c : Tr × Tr := (tieT% scC06 3 5 "m", tieT% scC06 3 6 "m")
theorem rC0669 : qC0669.run scC06 [] aC0669 [fC0669a, fC0669b, fC0669c] = true := by decide +kernel

noncomputable def tC060 : Tr := srch% scC06 nC060 "t02t2t2t2m1mmm1tm1mm0ttm2mmm2mm2tmm1t1m0mmm0tmmtm2mm01t12t21mmmm21mmm201mm1tm2mtmmtm2mm0mm21t1mmm0tmmt1m0mm2m1mm1tmm0t1mmm21mmmt020tmttmmmm1mm2m1tm2mmtm0mm20t2m1m0mmmm10tmmm0t2mmmt0mmmtt2m1mm22mm1m0m2mmt2m12m1mm0m2mm2m1m00mmm120mtt2mm0mmtt2m1m0mmmmt1m0m22mm1t2mmmmtt0mmmm0t20m0tmmm0m1t2mmmtm2mmtt20m0m2mm0m1m2mmmm2tt2m1mmt2m1mmmtmt2m1mm2mm1t2tm1mmmt2mmmt0t2m1mm02mm2mmm0t2m1m0mmmt02mmm2mm1t12t21m0tmmttmmm1tmm0mtm1mm21t2mmm0t20mmmmm1t1mmm0m1mt2mmmt12mm02tmmtmmm1t2mmm0t21mmmmtm2mm020t12mtmm2tmmtmmt12m2mm2mmmt21tm0mmtmmtmm21t0mmmtmmtm1mm2t0tmm1mm0tmm1mmt10mm0mm10tmmm0mm212ttmmt2mmmtmtm2mmt02tmm2mm2mm02tmmm2mmtt2012mmmm1mm212mmm1m0mmt21mm1mm12mm20mm0mm21t21m0mt1mm21mmm1m0mtm2m1mmtt1m20m1m0m2mmmmm0t120mt2mm1mm0mtmmt0m21mmm20mm0m0mmtt120mm0mm20mm0m2mmmmt1t21mm0mm21mm201mmmm20tmm1mm0m2mm21t1mmm0tm0mmtm1m0mmt121m0mmm0m0mm12mm02mmt2mmm1t21m0mtmmt1m0mm1m0m1mmtt21m0mm1m0m2m1mmmm0t0m120tmmmm2mmtt210m10mm2m0mm0mm1m0mmmmt21m00mmm1tmt2mmm0mm12mtm2mm02m0mm2t2m1mmmmt20tt2m1m0mm20mm10mm0m2mm20t2mmmm10mm0mt02mmmmt20mm10mmm20mm10tmmmm10t02mm12mmm120mm0mm0t2mmmmt201mmm0m1mm21m0mm10mm0mm0t20mm1m0mm2m0mmtt2m1mmm02tmmmtm2mm20t0m12tmmtmmmtt20mm10m10mmm0mmmm0t2tm0mm1mm22t0mmmm1mt0mmmt2tmtmm1m2mm20tm2mmm1t0mmmtm2mm01t20m1mm10mmmtt21m0mm10mm0mmmmt0mt2mmmtt2m1mmmm1t20t1mmm1mm01mm1m2mm1200mtmmtm1mm0mtmmtm201mmmmt20mtm2mm10tmmm0mtmm20mm10mm0mmtt22m1m0mm112mm0mm0120mmmm2m1mm2022mm1mmm112mm0m2mm020mm10mmm2m1mm2t2m1m00tmmmm2m01tm1mmmm1t2t1m0mm1m0m2mm1m0mm21m0mt1mmm1m0mm0t02m1mm2m1mm02tmm1mm2mmt12mmm2m1m0mm02t2m1m0mt2tt2m1mm2m1m0mm2mm11tmmt2mm0mmt02mm2mtmm02mmtm2m1mm2tttt2mmmmmm1tttt1m0mmmmmm0tmm2m1tmmmt2m1m0m2m0mt2m1mm2m1m0mmm1t1m0m2t021tm1m0mmt2mm0mm12m1m0mm210mmmmt21mmmm1tttt221mmmmmmmm20tttt1mmmmmmt1m0mm1m0m2mm0tttt0mmmmmmtm2tmm1mmt1220mmmt1mm2m1mm20t0tmmmmt1mmm0mt2mm2m1mm1tttt221mm1mm1mmmmmm20tmm2mm0tmmt0mm12mmmt1m0m21m0m22t1mmmm1mtmm21m0mt2m1mm1m0mm1m0m2mt1mmmmt20mt20mt2mm0mm01t1mm2mmtmtmm1tm2mmt2mmm20tttt0mmmmmmtm0m2mm10tmmtm1mm0mtmm0m1t120tm2mmt0mm2mm00mmtmmt20m1mm0m2mm02mm210mmmm20tttt1mmmmmm120mmm2mt1mm1mm10tmmtm2m0mm0ttmmmmt02tm2mm1mtmm2m12mmm20tttt2m1mmmmmmm10mm0mtmmt20m20mt2mm0m2m1mm10mt2m0mm0mm0mtm2mm0m10m12t2m0mm12mtmmmt0mm0mm2t2mm0mm1tm2mmm20m2mm0m1tm1mmmmt2tt2m12mm0t2mmmm22m1mm12mm0m0mm2t2m1mm2m1mm1t2m1mm2m1mm02mtmmt122mmmmt2m1mm2m1mm11tt21mm2mm2mm2tm2m1m0mmtmm0t2tmmm2t2mm10mm2mm20tmmmm2tmmt2mmt2mmm0t200mm2mm10mm0mm20mt2mm2mm10t1mmm0tm1mmm0mmt2tmm1m0tmmm2tmt2mmm1m0mtmm2t2t2m1m0mmm1t1mm1m0mm0t20mmm2mm0t2mm2m1mmm2t2mm12mmm12m1mm0t2m1mm02mmm2m1mtm0mttmmm1t212t1mm1mmtmm0102mmmt0mmm2t1mmmm1t1mmm0t2mm2m1mm2m1mm21t21mm1mm12mmm02tm1mmt0mmm2t1mm1mm1mm12mtm1m0mm0tm2mm1t2mtmmmtmm02t0t2mm2m1mm2mm0tm20mmmt0t2mmmm20mm0m1mm1t0tmmt2mmm00mmt2mm21mmmt0tmm02mmm0t0mm2mmt02mmm2m1m0mm2tt2m1mmmtmmt01tm2mmtmmm121mm1m0tmmtmm0tmm2m1mm"
theorem cC060 : scC06.run [] [] tC060 nC060 = true := by decide +kernel

noncomputable def tC061 : Tr := srch% scC06 nC061 "tttttmt2mm2t2tmmmt2mmm1tmtmm0tmmmtttt2m1m0mm2m1mm2m1m0mm2m1m0mtmmt1mm2m1mmtt2t2mm02tmm1mmm1tmtmm0tm2mmtmtmm2t2m1m0mm2m1mm1t0m2mm1mm0t2m0mmtm2mmt2m1mm2m1mmtt12012tm2mmmmm2mm002mmm2m1mt0mmt0mmm22t2mmm1tmm0tmmtmm121m0mmm00tmm2mmt2m1mm02mmm2t2m0mtmm2mm1t20mtmm1mm2mm0t0m2mmmt2m1mm02mmmttt2t2m1mm2m1mm1t2mm1mm0t2mm12mmmt2m1mm2m1mm2tt2m1mmm2mm1t2tmm1mm1mm0t0m2mmmt02mmm2m1mmt022mtm0mm1t2mm1mmtmmt1mm2m1mm2t2m1mm2m1mm1t1m0mm21mm1mm00tmm2mmtm2mmt2t2m1m0mm2m1m0mm01tt1m2mm1m0mm12mm02mm2mmt1t2mm0mmm20mm10mmmt2mtm1mmt2m1mm2m1mm2t2ttmm2mm1tmm0tmmtmm2tm2mm1t0mm1mm0t2mmmt2mm2mm1t21tmm0tmmm1tmm0mm21tmm0tmmtmm1tmm0tmmtmm0t20mm01mm1mm02m1mm2tm2mm1tmmtmmt2m1m0mm2tmm1m0mmttt2t21tmtmmm12t1mm1mmtm1mm0t0mm2mmt2mmm2tt2m1mm2m1mm2m1m0mm1t2tm0mm1mm12mm2mm0t2mm02mmmt2mm1mm1t21t1mm21mmm0t1mm1mmtm1mm12tmmm0tm1mmtmm12t21mmm1m2mmt1mmtmm02t2mm0mmt2mmm2t1mm21mmmt1mm1mm0t20tmmtmm10tmmtmm0tm2mmtmm02tm0mm1tm2mmt0mmm2t0mm02mmm1t0mm1mmtmmt2tmt2mmm1tmm0tmmtm2mm2tm2mm1tm2mm0tmtmmm2t2t0t1mm2m12mmmm2m12m1mtmm0mm1t21m0mm1m0mm21tmtmm0mtmm1m0tmmm0t20mm1m0mm20tmmm0m1mmtt2mm2m1mmt2m1m0mm2m1m0mm2t2t2mm2tm1mmm1m0tm2mmtmm2tt22mm1mm2m1m0mm2m1mm1tmm00mt2mmmtm2mm01t0122tmmmtmmm2mm12ttmmmt1mmm0tm2mm2mm02tmm1ttmmmmtt2mm2m1mmt2m1mm20mm1mm1t2mtmmtm22mmm0tmmm1t201t21m0mm1mm211mmm1mmt21mm1mm012mmm21mmmt1m0mm12mm0mm1tt1mm1m02mmm21mm1mm0t20mm1mm12mm2mmtt2mmmm121t2mmm0t2m2mm2mt0mmmt2tm1mmm2tmmm2t1m0mm1tt2m1mmmm0mm1tmmtm0mm201t02mm2mm0tm2mm2mm2t0mm0tmmmt0mm0mmt21m0mmm21m0mm01tmmmm0t21m0mm10mmm021mm1mmm2t1mm1mm1tmmm0tt022m1mm10mm0m2mm202mmm10mmm20200mmm0mm2mm1012mmm21mm0mm02mm2mm02t120mm0mmm0t2mm2mm2tmmm1t20mm1mm210mmm1mmt02mmm0t2mm2mm2mm2t02mm2mm02mm2mm1t01mm2mm210mmm0mmt02mmm02m1mm2mmt1t22mm1mm22mtm1mm1mm0tm2m1mmtm2m1mm2t2m1m0mm2m1m0mm1t1mmt21mmm21mm1mm0t0mm0mmt2mm2mmp0;tt2m1m0mt2t2t2m1m0mm2m1m0mm1t21mm1m0mm1m0m2mm00mmtmm2m1m0mt2m1mm2m1m0mm1t211m0mm0tm20mmmtt20mm1mm1mm2m1mm11mtm2mm0tt2mmm1mmttt1m2m0mmm1mm12mm0mm1m20m1tm2mm20mtmtmmtmm0mt2m1mm21mmm0t02tt2m1mm0mm2mm10mtm2mmt12mmm2m1mmttt22m10mm0m0mm121m0mmmmm20mm12mmm202mmm120mmmm20mt2m1m00mmm2mm10mt1mm21mm1mm0m2tmmtm0mmt122tmmtm1mmt2m1mm2012mmmmm0t02mmmm2m1tmmm2t2m1m0mm2m1m0mm12t1m0mm1m0mmtm1m0mm00t2mm2mmtm2mmtt2mm2m1m0mm22mm1m0mtmt2mm2m1m0mm2t2m1m0m2m1m0mttm2mm2m1mmm1t1m0m2t21mm1m0mm21m0mm1m0mm2t1mm1m0m1mmtm1m0mmm0t20m2tmm1tmmm10m1t2m0mm0m2mm2m0mm0mt2mmmmt2t22m1mm121mmm0mm22mm1t2m1mmm02mm2t1mmmtm1mm1tm21m0mmm0t20mm1m0mm20mmm2m1tmm0t2tmmmmtt22mm1m0m2mm2m1m02mmt2tm2mm1m0mm2t2mmm1m0tm2mmt2mm2tm2mm1m0m2mmt2m1m0mt2m1m0t2mmmt2t0mmm1m0tm2mmt2m1m0mm2tr0mmmmr0mmmm1m0tmr0mmmmtr0mmmmr0mmmmt2m1m02mm2m1m0tr0mmmmmtr0mmmmr0mmmmmmm12t2t2mmm1m0m2m1mm2m12m1mmmt212mm01mm2t1mmmmm21m0m1mm1m0mm02m10mmmt22mm1m0mm2t2mmm1m0m2m1mmr1m0mt23tt13mm0mm3m0t2mmmmt3m2m1mm3m2m1m0mmt2m1mtmm2m1m3mm1tt31mm1m0mm1t3mmm0mm31mm2tmm1mm0tt03mmm0t1mmm3mm3m10mmmt3m2m1mm13mmm3ttt3m2m1m0mmmmm2ttt2m1mmmmm0ttt131mm2mm3m2mmmmmt3m2m1mmt3m2mm3m2mm0mt03t3m2mm3m2mm2ttm0mm3t2mmm0mmt11m3mmm11mm3mmt3mmm3ttt0mmmmm2tttmmmm1ttt1mmmmm0ttt13mmmmmmt03mmm3mmmm"
theorem cC061 : scC06.run [nC060] [] tC061 nC061 = true := by decide +kernel

noncomputable def tC062 : Tr := srch% scC06 nC062 "tttttmt1t20mmm21t0mmm0tmm2tm0mmm0mmttm20mmm0tmm20t2mmmtm2mm1mtm0mmt120mmm0m2mm120mmm0mmt1t201mmm0mm21mm0tmmmt0m2mm0m2mm1t201mmm0mm210m2mm0mtmm1m0mmt02mm2mm02mm2mmtt120t1mm12mmmt1mtmmtttttt1mmmmmmmm1tt0mm0mm02mmmt0mmt0mtmm0mmt02mm2tm2mm1mm10m2tmmtmmtmm121t0m2mmt0mmm0tmmtm2mm0t1tmmm1mmt1mm1mmt012mmm2mm02mm2m1mmt12t01mmtt1m2mmmm012mmm1mmt10mm0mtmm01mm1mmt20mtmm10mm0mm20mm10mmm1201tm2mmtm2mm1tmmtm2mm01mtmmt1mm1mm02tmm1mm2tmm1tmmmtt1t210tmmtmm0t2mmmt1mm2mm01tmmtmmt1mm1mm201t2mm2mmtm2mmt1m2mm1mm01tm2mmtmmt1mm1mmt20tmmtm2mm01tmmm1tmmm02tmm1mm2tmm1tmmtmm1t210t2mm2mmtm2mm0t2mm2mm2tm1mmtmm0120mmtmmt2mm2mm12mm2mm2102tm1mmtmm2mm021mmtm1mm12mm2tmmtmm01t21mmm20mm0mmt2mm21mmm12mm2tmmmt20tm0mmtm2mm01tmmtmm1tmmtmm02t0mm2mm11tmmmtmm20tmmtmm1tm2mmtmmt12t10t21mm1mm210mmm10mmm21mmtmm0210tmmmt0mm0mm0tmmtmm21tmmtmmt0mm01mmm01210t2mmmtmm0tmtmmtm2mm01tmmt2mm2mmt1mm1mm02t1mm1mm1tmmmt21mm1mm21mm1mm12t1mm1mmt1mmm2t0mm0mm0tmmtmmt01201mmtmmt1mm1mm20tmmtmm1mm12mtmm20mm0mm012t0mm10mm0mm1tm0mm0tmmm2t10mmm01mm1mm1tmmtmm12tm1mmtmm20tmmtmmtm0mm0t22tmm1mm11tmmm0tmmm220mtmm10mmm1t02mmm21mm1mmt0mm2mm2t2tmm1mmt02mmm2m1mmt1t2mm0m1mm0mtmm1t0mm02mm2mmt0mm2mm121t02t10tmm2mm0m2mm10m2mm02mmm1t0tmmm0m2mm0tmmtmm2t1m0mm1m2mmt1m0mm21mmm021t0tttmmmmt2mm2mm0m2mmt0ttmmm21mmm0mmt1t20mm0mm2m0mm0m2mm10m21mmm0m2m1mm2t12mm20mm0mm1m02tmmm21mmmt12mm0mm12m1mm0tmm2mm0t210tm2mmt2mm2mm0tm2mmtmm01tm2mmtmm1t2mmmtmm20t112mmm2mmm1ttmm2mmt2mm2mm10t2mmmt0mm12mmm0t2mmmt2mm2mmt2t01mm1mm012mm2mm1mm1t0mm0mm0tmmm20t1tm2mm2mm12tmmm2mmt1m2mm12mm2mmt100mmm02mmm01tmm2mm12mm2mm01t201tmmtm2mm1tm21mmmt2mmmt10mm0mm01mm12mmm20t120mmm0mmm1tmtm2mm2tm0mmtmmt102mmm0m2mm0m12mm2mmt210tmmtmmt0mm0mm01tmmtmm1tm2mmm210tmmtm2mm0tmmt2mm2mm0t1mmm1tm2mmt2mm2mmt1t21mmm21mm1mmt20mm0mm20m1mm0mm12t21mmm12mm0mmt1mm1mtmm20t1mm2mmtm1mm0tm2mmtm1mm0t2t20mm10mm0mm02m1mm2mm1201mmtm1mm10mmt0mmm2tmm0m1mm2t02m1mm2m1mm0m2m1mm10t21mmmm21tmmtmm1mtmm20mm10mmtm0mm12t2t0mmm01mm1mm02tmm1mtmm2tmm1tmmtmmt0t1mm12mm2mm21mm1mm210tmmm0mm01mm1mmt0tm2mmt2mmm20mm10mm0mmtt1t20t120mt121mmtmm20tmmmmt1t21mmmmmm1t0m21mmmtttt0m2mmmmmm0mt20mmtmmt12mm2mmm2t0m121mmm2mmt0m10mm2m0mmm10m2tmt0mmmtmtmm0mt2mmtmmmt12t12tmm2mm20mm0mm1tm2mm02tmmmmt12tmm1mm02mm2mm1tm21mmm02mtmm2tmm21mmm20t12m1mmm21mm1m0mmt21mmm12t0mmmm0mm0t2m1mm102m1mmm2mmt10mm2mm12mm2mm12t122mmm02mtmm2mtmm1t21mm1mmm0tmm2tmmt1mmmt12mm02mtmm2mtmm1t2mmm0t2m1mmm2t21mmmmm20t12t0mmm0mm02mmm120mt1mmm0mm0mmt21m0mm10mmm102tmmmtm2mm20mmtmm0t120mm0mm02mmm120mmm2tmm0mmt210mm0mm1tmmm120mtmm0mm2tmmm0t120mt121mmm20mmmt1t21mmmm2mmm0m12tmtmmtmmt2mmtmm20m1t2mmt0mmmt2mmt2mmm0m1t2mmt2mmmtmmmt12t1tmm02mm2mm12m1mm0221mmmmtm2mmt12mm0mm1m02mmm20t12mmm10mm0mmt1mm12mm2mmt01mm1mm01m0mm12mmm12t121mmm0m2mm1t21mmmm0tmm21mmmt12mm0mm1t2mmm0m2mm20t120mmm2mm120mmmm1t02mmm0m2mm2t0mm0m1mmtmm0t12mm2mm12mm2mmt1m0mm21m0mm1mtmm20mt12t1m0m2t0mm1mmt1mmmt1m0m20mmmmt1m0m2tmmtm1mmt1m0m2m1mmm0tt2210mm0mm10mm1mm120mmm2m0mmmm2t1201mmtm2mmtmm2m0mm120tmtmm2t1mmmm0tmmt2mmm2t0mm0mm0mmt120tmmm0mmt2mm20mm0mm120mm0mm20tmtmmmt0m1mmm1m20mt21t0mmm0m12mmm10mm0mtm1mmtt10m2mm0m2mmmm10mtt20mm0mm20mm0mmtt20mm0mmmm0mt20mtmm0mmtt20mmmmm0mt21t0m2mmt1m0mmm0tt12mm2mmmmt120mmm2m0mm12t0m2mm0mm0mm2tmmt0mmm11mt20mm0mmt0m2m1mmm0tt1mmmm1t20mmm20mm0mmttmmtm2mm1m20mt1t20mmm0mm20mmmtt12m0mm20mmmmm0mt210mtmmtmm0mmtt210mmm1mmmmt0t120m2t0mmtmm1tmtmmtmm210mtmm0mm0m1tmtmmm0m2tmm1mmm2t2t00mmm0tmmtm2mm01tm0mmt0mmm1t1mmt0mmmtm0mm20ttm2mm0mmt0mm0m2mm10tt2mmm1mmt2mm2t1mmmm0t2mm2mmtm0mm1t21t0mm02mmm0tmmtmm01mtmmt1mm1mm120t0mm0mm1t2mm2mmm0t0mm0mmtm2mm02tm0mmtmm2t1mm1mmtm0mmt2t0mm0mm10mtmm0tmmm0t2m1mm2m1mm2tmtmm1tmmtmm0m2t0tt120mm1mmmmm2tt02mm2mm20mm0mm20mm10mmtmm1t01mm2mm10tmmm2mmt2m1mmt0m2mm0t2mmmm20mt0mt2mm2mmtt0m2mmmm0m1t210mmmmtt20mmmmmt0mmtt0mmmm1t21t0t0mmmt1mmm0m1t0mmm0mm0tt1mmmmt0mm0m2mmt0t1mmm10mm1mm0m11mm21mmtmm10m2t0mtm2mmtt0m2mmmmt210mmm0mmtt10mmmmm0m2t12mmmtt1mmmmt0mmtt0mmmmt0tt2m1mmmm2tm2mm1t1mm2mmtmmt20m0mm10mm0m0mmtt20m0mm10mm0m0mmmmmm"
theorem cC062 : scC06.run [] [] tC062 nC062 = true := by decide +kernel

noncomputable def tC063 : Tr := srch% scC06 nC063 "rp0;ttttmt2tmmtm1mm2t0mmttttmmmmm1t21mmmttmmmtm0tmmmttttt2m1m0m0mm2m1mm2m1mm22mm1m0mm0t2t0mm0mm1m2mm2mmtmmtt02mm2mm22mm1mm2t1mm0mm1t2mmm0tmmmttt2t2mm2m1mm1t2mm20mmm0tm2m1mm2mtm0mm02tt2m1mmmm1tt1mmmmtt2mmmmt02mmm2m1mmt2tm1mm1m0mt2m1mm0mm202mmm1t1mmm02mm2mmt12t02mmm2m1mmtt2mm1mm1m0mm0t0mm2mmttm2mmt0mm0mm2t2m1m0mm02m1mmm1t21mm1mm21m0mm1m0mm0t02mm2mm02mm2mmt2mmt1mm2mmttt2t2m01tmmmm12tm2mmtmm0tmmm01t21m0mm1m0mm12tmmm02tmmtmm2mmt20mm1mm20tmmm10tmmm0mmt02m1mmm2m1mm2t20tm2mmm1t2mm1mm0t2mm0mmtm0mm2t02mmm02mmm1t01mmm21mmm0tm2mmt01mmm2mm1t21t1mm0mm0tm2mmtmm1tmm0tmm0mm212t0mm1mmtmm0t1mm12mmmtmm01tm2mmtmmtmm0t20tmmtmm10tmmtmm0mm02t2mmm1tm0mm2mm2m1tmmmt2tmm1m0mm2tmm1m0mmt2t02t2tm0mm1mm2t2mmm1mmt120mm1mm2m1mm121m0mmm2m0mmt2mm2mm02t2m1m0mmtt0mmmm1t1m20mm0mmtt21m0m2mm1mmmm2tmmt10mmmtt0mmmmt2tm2mm1m00mmm0tm2m1mmm1t201t20mm1mm21mmmt0mm12mm2mmt2mm02mmm01t0mm20mm1mm02mmtmmtm2mm21t20mm1m0mmtt0mmmm021tmttmmmtmmt1mmmt12mm0mm12mm20mmm012tmtmmt0mmtmm21tmmmtmtmm2tm1mmt1mmm0t20t0mm2m1mm0t2mm2mmm10t0mm2mm02mmm00mtmm0mm02t2m0mmtt0m2mmmm1t0mmttmmmt2mmtt2mmmm22mt0mmm12t1mm0mmtmmtmmt2t2mm2mm1tmm00mmtmm2t2m1mm02mmm1t2mm2mm02tmmmtm0mm2t0mt02tmm1mmm0tttt2m1mmmmmmmt2m1m0m0m0mmm1t0m2t12mm0m2mm1tttt2mmmmmm20mtmm0mmtt1mm1mm21mm1m0mmt21m0m1m0m2mm1m0m21mm0mmm0t10m2t20mm10mmm120mmmmt21mmm0tmm21mmm0mt2m1mm2m0mmt0m1220mm0mm0m1mm0mmmt2t0mm2mm1t1mm1m2mm0t2mm20mm1mmtm2mm2t02m1mmm2m01mmm1t20mm0mm21m0mm1m0mm0t02mm1mm2m0mm02mmmtt0mt020t2m1mmmtmtmm1t012mm2mm2mm21m0mm1m0mmttm20mm0mm20mtmm10mmtmmt2m01mmm2m1mm2t0mmm1t21m0m2mm1m0mmm0t0m2m1mmmt22m1mm1mm2m1m0mm2m1m0mt2m0mt2tm2mm1m02mmm0mmt0m2m1m0m0mmmmrp1;tttttt1mmm1tm2mmmt12tm1m0mm1tmtmmmtmt0mm0m2mm1t2t1m0mmm0mm20mm1mmtt0m2mm2mm01mmmtt12t0m2mmt1m0mmm0mtmmt2m0mmt0m2mm2mm12t1mm0mm01mmm2tmm10mmm1t2t1m0mm10mm0mm012mmtmmtmm21ttmmm0mtmm01mmt1mmt1mmmtt02mm2mm2m1mm20mm10mm0mmtt12t1tmm0mtmm1tm20mmm0mtmmt01mmm01mmtmmt20mm10mmm012mmm2m1mm12t10tmm2mm0tm1mm2mm012tmm0mm2mtmm1m2mmt012mm2mm1mm102mmm0tmm2mmt20mm10mm0mm120tmmtmm00mmm0mm1t2t102tmmtmm2tmmm0201mmmtmmt2mm2mm01201tmmmtmm0tmm1mm21tmmtmm01mmm120mmm2mmt012m1mm2mm12mm2mm012tm1mmt0mm0mm2tmmtmm12mm2mm21t021t0mm0mmtm2mm1tm0mmtmm2tm2mmtmm021t0mmmt2mmm1t0mm0mmt0mm0mm2t0mm1mmt0mm2mm0t210mmtm0mm10mmtmm210tmmtmm0mtmm0t1mmm1tmmmt210mm0mm1tmm0mm21m0mm10mm0mm1t021tmmtmm1tmmm2tmmm021tmmtmm1tmmtmm2tm1mmtm0mm0t201mmm10mmtmm120mtmmtmm20mm0mmt21mmtm0mm201mmtmm1m0mmtt200mm0mm101mm0mm0m0mm20t0mm0mm02mmm10tm2mmtmm0mm02t20mm10mmm0t2mmm2m1mm1t10mm0mm210mm0mm0mtmmtt0mm2mm0t2mmmtmm2t2m1mm20mm1mm1t10mm2mm12mm2mmt0mm02mmtmmtt1t20t120m1tmtmm2tmmm0m1tmmtmm20m1t12mmmmtmm0m1mtmmmt121mtmmt02mmm1mm20t1mm1mmtm2mm0tmmtm1mm120tmt2mmmtmm0t2mmt1mmmtmm20t12mmm12mmmt1mm12mmm0t2m1mm2mmt1mm1mm1t20m0tmmm0mtmm0m20mmt0mm0mm0t20m1mm0m1tmmmmt201tmmm1mm10tmmmt0mm0mm201t2mmmtmm1tmmtmm0t1mm1mm1tmmm21m0mt20tt12mm0mmmm1t21mmm1m2mmt2mm20mmm0tt12mmmmm1t2mm2mm2tm0mmtmm1t20m21m0mmm0m20mmmm20mt0mmtt1mmmm0mttmmttmmm1m0mt20tt12mmmmm1tmmtmm1t0mm0m1mm0tmmtm2mm21t0m2mmm0mtmttmmm1t0m2mmm0mtmmt20tt0m2mmt0m2mmmmt20tmmm01mtmm1mm02tmm1tmmtmm2tm0mm1tmmm10t0m12mmmmt210mm0mm01mmm102mtmm2mm20mm0mm0t0m2mmmt20mm1mm20mm01mm1mm20mt0tt2m1mmmm22tmmm1tmmm0m2tmtmm1tmmtmm10mt210tmmm0mtmm0ttmmm1tmmm20m1tmmtmtmm10mtmm0mtmm0mt20tmmm0tmm1tmmm20mm10mtmmt0mmmmmttttttttz0mz0mtzm0mt1mmmt0tmmm010mmmmtt01t0mmmmtmm010mmmtmm0t01mmm10mmmtmmtt01t0mm0mmtmmt01mmmm01t0mmmt0mmm1mm0t10tmmtmm0tmmm10tmmtmm0mmt1m0mm1m0mmtt01t01tmmmtm1mm01tmmtmmtm1mmt01mmm01mm1mmt01mmm1tmm0mm010t1t0mm0mmt0mm0mm1t0mm00mmm0tmmtmmt01tmmmtmm1t0mm01mmmt0mm0mmt01tm0mmtmm10mmm010mtmmt0mm0mm1tm0mm0mmt1t1mm1mm0tmmtmm11m0mm00mmtmmt010t0t11m0mmm11m0m1mm1mm1tm10mmmtm10mmm1t01m0mmmt01m0m1mm10mmmm0tmt1mmmt0mmt0mmmt1t0mm01mmm0tmmtmm1t01mmmt01mmmm0tmtmmtmt10mmmmt010tm1mmt1mm0mmt01mmm01mmm10tmmtm1mm0tmmm01t01mmmt0mmmt0mmt01mmmm10tmm1mtmmtmtmmt1t1mm1m0mm010mm0mm1mm01t1mmt1mmm10mmtmtmm1mt0mmmmtmm"
theorem cC063 : scC06.run [nC061, nC062] [] tC063 nC063 = true := by decide +kernel

noncomputable def tC064 : Tr := srch% scC06 nC064 "rttt2t12mm0mm12tmmtmm0mm01t201mmm01mmm12mm20mmmt2m0mm20mm10mmmt2mm12mmm2t2tm2mm01tmmtmmm21tm2mmtmm01t2mm1mmt2mm1mmtm1mm01t12tmmtmm20tmmtmm0tmmm201t1mm2mmtmmtmm01tmmt2mmmtmmt02m1mm12mmm012tmmtmmm12tmmtmmmt2m0mm2tmm01mmmt2t12t1mm2m1m0mmt20mmm201mmmm0t2mm2mmt2mm2m0mm012t2tm2mm0mm2ttt2mmmmm0ttmmmmt21m0mm1mm20tmmm1m0mmt02mm1mm0tmm1mmt2m0mmt2mm2m1mm01t212t1mm1mmtmm0t2mm1m2mmtm2mmt01m0mmm12mm0m0mm201t021mmmm21mm1mmt12mm2mm120mmm0mmt1mm1mm01t2m1mm2tmm1mmt0mm12mmmtm20mmmt20t1mm1mmtm0mm10tm2mmm0mm012t0mm0tmmmtm2mmtm0mm2tm02mm2mm1t2mm2mmtmmt2tm2mm01tmmmm2t1mm2mm01t2mm2mmtmmtmm2t2t1m0mmm0t11m20mtmt2mmm0mm20mtmm10mm0mmmt12t0mmmmm02tm2mm1mmm2m1m0mt1t2mmm0mtmm2m0mm01t0t21t21mm0mmt1m0mmm210mmm1mm10mm120mmm0mmm2t12mtmm2mm21m0mm0mmt1m02mmm01mm2mm1m0m2t0t2mmmm0m2mtmmt1m0mm0mmt20t12mmmmt20mmm01mm1mm0t12m1mm2mmm12t1mmmtm0mmtm2mm0m2t20mmm20mm0mm10tt2mmmmtm21mmmt2mm0mmt2ttm1mm2m0mm01t0mm01mmmt2mm2mmtm2mm12t2mm12mm0mmt02mmm0mm0t2mm02mmmt1mm1mmtt2tttt1m0m2m0mmmmmm0tttt11m0m20m2mm20mm1mm0m220mm0mm10m2mm0m1mmmmmmt012t2m1m0mm2m1mmt201mmmt0mm1m0mm12mm0m2mmt2m0mm2m1mmt2m1mm2m1mm22m0mttmmm01t20mm1m0mm2t0mm1m0m2mm0mmt2m0mm0m12mmmt2m01mmm022m0mm1mtmmm2m0mt1m0mt2m01mmm2tmt2mmm1m0mm2m0mt1m0mm2m0m2mmmttt2t2mmt2mm2mm12tm1mmtm1mm0t2mm2mmt2mm1mm2t2tmm1m0mm12tmmtmm0mm1t21mm1mm21m0mm1m0mm0t2m1mm20mm0mmt2m1mm2m1mmt2t2tmm1tm2mm0mm2t2mmm01t21mmm1mmtmmtmm01t12tmmm20mm0mm21m0tmmm1tm2mm0mmt20mm01mmm20mm01mm1mmt2m1mm2m1m0mm12t2t2mmm1t20mmmm0tmm2m1mm1m0mt2mmmt21tmm0tmmtm2mm1tmm0mm1m0m2tm1mm2mm0t20m0mm0t1mmm1mm0m120mmtmmmt2m12mm0mm2m12m1mm0mmtt2tttt2m1m0m2mmmmmm0tttt121m0mm1m0mm20mm10mm0mmmmmm2ttmmtmmt12m1mm0m2mm12m1mm0m2mtmm2m1m0mt2mt1m0m2mm1m0mm2m1m0m2mmmtt0t10t10ttmmmt10t1mmmmt0m1m0tmmm0mm0t1m1mmm11tm0mtmmtmmm0tttttt1mmmmmmmmt1t0mm0m10mmmtm0mm10m1mm0tmmmt0m11t0mmm0mtmmt10mmmt1mmmmt10t10mt1m0mtm1mm1mmm101tmmtmmm0tm1mmtm01m1tmmmmt1t1mmmtm0mm1m0t1mmmm0t10tm0mmmt0mm0m1mm10mm0tmmmt1mmt10m1mm0mm10mm0mm10t10ttt1m0mmmmmtm1tm0mmm0ttmmmt1m0mmmt10mt10mmmt10m1mmmm01mmm100mmm0mmt1tm0mm0tmtmmm10t1tmmmt101mt01mmmmmm1m0tm10mmmmtmmt0mt1mmm0tm0mmtm10mmm0t10tmm1t0mmmmmt100mtmm1m0mm0mm1010mmmm0m10tmmmmt10mm01mmt101mmmm1mm10tmmtmtmm0ttm1m0mmtmmm0t0tttttt11mmmmmmmmm1t1t01mmm0mmm10mm0tmmmt1mmmt10mt1m0mmt1mmm0mt1mmtmmmtt101m0mm10mtmmm0m1mm10101tmmmmm1m01mmm010mmmm10t0tmm1mm1m0t1mmmtm1mm1t0tmmmt010mtm1mmmm00m11mtmmm1mmt0tmmmm0t10mm0tmmmt1m0mmmt10mm0mm10t1mmmmtm0mmt10m10tt10mtm1mm0m1mm10m10mmm0mt1mm10mm0mmt10m1m0mmr0m0mm0mmmmt10tt1mmmmm0tm0mmt1mmm1tmm01tmm0tm1mmmtm1mm0t0m1mt1t0mmmmtmmt10mm0mmm1t0tmmm0tm10mtmmmt10mmm1m0mmt0mmt0mmm0m10tt1m0mm10m1mmmt10mtmtmmmmt10mmtm01mmm10mmt0t10mmm10mm0tmmmtmm00m1mtmmm0t0mmt10m1mmmmt1m0mm1mmmt1t1t1mtmm0mmt0mtmm00mmm1t1mtm0mmt1m0mm101mmm0m1mm0tt1mm1mm10mtm1mmmt0mm1m0mtm1mm0tt101m0mmm0mm01mtm1mm11mmm1t01mmtmm0t1mm1mmm0t1mmmtm10mmmt1tmmtm0mm1tmmt01mmmmt11t1m0tmtmmm1mtm01m0mmm0t1m0mmt10tmmm0m10mmm101m0mmmmt1mm1mtm0mm00t11m0mmm1tm01mmm10mmm1t1mm0m1mmt1mmmt1m0mm10mm0mmmmm"
theorem cC064 : scC06.run [] [] tC064 nC064 = true := by decide +kernel

noncomputable def tC065 : Tr := srch% scC06 nC065 "sp0;tttttmt0tm10tmmm0tmmtm0mmtm1m0tm1mmm0tt10mm0mmm1m0mmt1tm1m0mm0t1m0tmtmmtm1mm0mt1m1m0mmttmmmt1mm1t1m0mtm1mmm0t10tmmmm10m0mt10mmm1m0mtm1mm0t1mm10mm0mtmtmmmt1mm1t1m0mm1t1m0mtm1tm0mm0mtm1m0mm0mt1t1m0mt1m0mrmmmmm0t10mtm0m1rmmmrmmmm0m1t1m0mrmmmmt10mrmmmm0m1rmmmrmmmrmmm1m0t1m0mt1m0mrmmmmmtrmmm1m00mt1rmmmrmmm1mrmmmrmmm0tm10mt10mt10mtm10rmmmrmmm0mrmmmm10t10mrmmmm10rmmmrmmm0mrmmmrmmm0mt10mrmmmm10rmmmrmmm0mrmmmm10t10mt10mrmmmm0m1rmmmrmmmm0m1t1m0mrmmmmt10mrmmmm0m1rmmmrmmmrmmm0mt10mt10mrmmmm10rmmmrmmm0mrmmmm10t10mrmmmm10rmmmrmmm0mrmmmrmmm0mt10mrmmmm10rmmmrmmm0mrmmmmt1tm1tm1m0mmmm1rmmm0tm10t10mmm10t10mrmmmm10rmmmrmmm0mrmmmt10rmmmrmmm0rmmmmrmmm0mtm10rmmmmmtm10tm10rmmmrmmmmmmmm0tm10mmmmrmttttt0q0;q1;01mm1mm02mm2mm01mmmmmmt0t10mmm10tmmtmm0mmt0tmmm1mm0ttt10mmmm1mm10mm0tmmmt1mmmt0tt10mtm1mm0mm101tm0mmmt1mmm0mtmm10t1t0mmm0mmm1ttm01mmmt0tmm1tmmmmtmmt0mm0mmtt10mmm1tm0mm01mmm1t1mmmt0tmmm0m1mtmmt01t0mt1mmm0mmt0m1mm0mm1t1mm0mmt0mtttmmmm0mm010tmmtmm0tmmtmm0tt1mmm1mmtm1mmtt0t10tmmtm1mm0t1mmm1tmmm10t1mm1mmt0mm10mmm0tmmt1mm1mmtt01mmt0mmm10mm01mmm1t1m0mm1mm0t10mmm1mmt1mm0mm0t101tmmmt1mmm01mm1mm101tm0mm0mmt1mm1mm0t1mm1mm1tmmmt01t1m0mm0mmt0mm10mm0mmt01mmm1mm0t11m0mmtt0mmmm1mmt1m01mmm01mmmt01t001tmmm1tmmmt1mm10mmm01t0mm010mmmm0tm1mmt0mmm1t0mm0mmt0mm0tmmm0t10tmmmtmm1t0mm0mmt0mmmt1tm0mmm1t0mmmmt1tm0mm0tm0mmt1m0mmtttmmmm11m0mm001tmmmtmm1mm010t10t1m0mm10mmmt1mm1m0mm0tm10mmmt1mmm10t10mtmmtmm1tm0mtmm0mmtt10mmmm10mt1mmmtm0tmm10mmmt0t01mmmm1m0mm010mtmm0mm1t0mmmt0m1mm0mmt1t0tmmtmm00mm1mm0tm10mmmtmm10t1t0mmm0mmt10mm0mm10m0mmtmmtmtm01mmm0t01mmm1m0mmt1m0mm1m0mmt010tm0mmtm1tmmmt0mm0m1mm10tm1mmtmmt0mmm01t010mmmm01tmm0mmtm10mmm0ttmm1mmm10ttmm1tmmmtmm01tmmmm1t01tmmmm1tmmt0mm0mm0tt0mm10mmmt1mm10mm0mmt1m0mmt1mm0mmp1;ttttstt0mtzmm0mtmt1mmmtmt1m0mmt0mm0mmttmtmmmtt0tm0tmmmt0mm0tm0tm0mmmmt00mttmmm0t0tt0m00tmtmt0m0mmmmmmmtm0m0mmmtm0mm0mmt0tmtmmm0mmtt0ttm0mmtmmtmm0t0mmt0tmmmmtm0mmt0tm0mmt0mm0mtmm0t0mm0tmmmt0mmmstt0t10tmmtmmt0mm0mm101tmmtmmt1mm1mm0tmmtmmt10tmm1mm0tmmtmm10tm1mmtm1mm0tmmtmm0t10t10mmmm1t0mm0mmtmm0t1mmm1tmmm10m1ttmm0mmt0mm1mm0mt1mm1mmt101t0mm0mmtmm1tmtmmtmm01mtmmtm1mm10t10mm1mm1tm0mmtm0mm1tmmtm0mm10tmmtm0mm0tmmtm0mmt0m1t01t10mtmm0mmt0tttt1mmmmmm10mmm10mmmt0m1mm0m1mm1ttm0mm01tmmmm0tmmtm1mm0t10m1t0mmmtmm0m1mmm1t00tmmm1tm0mmm01m1mmt1mm10mmmt0tmm1mm01tmmm1m0mmt10tm0mmt0mmtm0mm0tmtmmtmm10t0m1tmmmmt01mmm010mmmm0tmmt01mmmt0m1mm0mmt0m10m1tt0t1mmm1m0mm0m1mtmm0mt10mmm10m1m0mm1t0mmt0mmmmt0ttmmm1mtmm0m10tmmm1tm0mmm0m1t0tt1mmmmt1mm1mm0m1m0mmtt0m1mmm0mmmttt01tm0mmtm0mm1t0mm0mmtmm0101mmtmmt0mm10mmm10tmmtmm0tmmm0t10t1mmm1tmmtmm0tmmt1mm1mm10m1ttmmmtmmt0m1mm0m1mmt110mtmm0tmmm0tmmtmm110tmmtm0mm0tmmm01tmmtmmtmmt0m1t01t0mm0mtmmt0mm0mmt10mmm101mmm0mm0t10m1mm10mmmm1t1mm0m1mm0tm1mmtmmt01t0mmmtmm1tmmtmm0t10mmmm1t1mmt1mmmt0mmmt0m10m1t0tmmtmm0m1tmmtmmt0tmmm0m1mm0m1t0mm0mtmmt0mm1mmmttttttt0mmmmmmmmmm"
theorem cC065 : scC06.run [nC063, nC064] [qC060, qC061] tC065 nC065 = true := by decide +kernel

noncomputable def tC066 : Tr := srch% scC06 nC066 "uttttmttm1mmt122mmmm121mmmmtt12tm1mmtmmmt12t2mmtmmmm1mmt12tm1mmtmmm12t1mm1mmtm1mmtmmttt2t1mm1mm1t1mm2mmt0mm1mm12tt1mmmmtt1mmmmttmmm12ttm1mm2mmtmtmmtmtmmt12t2m1mm12mmmt1mm1m2mmt1mm0mm12t12mm0mm12mm0mmt1m0mm12mm0mmt2m1mm10mmmttt12t2tmm11mm0mm12tmtmmt2mmm0tm1mmtmmt12mm02mm2mm12tmmtmm02mm2tmmmt10mmm120tmmm0mm0mm12t12t2mm1mmt1mmtm1mm0t1mm02mmmt2mm2mm12t2m1mm1m0mmt1mm1m0mm0t1mm0mm1tmmmt12tmmm20tmmtm2mm0mm0211mtmmtm1mm1t1mmmtmm2tmm1mmt012tmmtmmm2tmm1mm120t2mm0mmtmm0tmmm0tmmmt12t12t121mmm0mm1ttt21mmmmmm0mmt1m2m0mm1tmm0ttmmmm0t0m2mm12mmmt12mmm2m1m0mm1t21m0mm1m2m0mtm0mmm0t0m2mmm2t0mmtm0mm1t0mmmtm0mmt12t21mmm1tmmm2t1mm1mmtmm02t2mm1mmt1mm0mm2tmmt0mm1mm21t1m0mmm0t12mmmm1tmm20mmtmm1t2mmm0t0mmmt1mm1m0mmt20t0mmmt2mm1mm10tm0mmtmm0tmmtmm10t22mmmm22t0mmmtm10mmm21m0mmtmm0t0mmm2m1mm122mt1m0mt12t0mmm0mm0mm1m0mmtt1m0m2m1m0mmmm2t1m0m0t1m2tmmmmtmmtt1m0m0mmmmt1m0m1tmmt2mm0mmtt1m0m21mm0mmmmt10m2t20mm0mm12m0mmm0t1mmmtm2mm0mt2m1mm2mmtt10m212m0mmm12mm0mm0m0mmmmmttttttttt12mmm1mmmmmmt1mmt1mm1mmtt1mm12mmmt12mmm12mmmttt12mmm1t2tmmmmtmm12tmtmmtmtmmtmmt12t0mm1mmtmmtmm21tmmtmm1t1mm1mmt2mm1mmttt12t2m1mm12mm0mmt02mmm1m0mmt12mmm2m1mm12t12tmmm0mm12tm1mm1mm0mmt201mmm1mm12mm20mm0mmt012mmm2mm120mm0mmmt12t12t1mmmt1mmm0tmmtmm2t1mmtmm0t11mmmm1mmt12tmmtmm20t1mmmm0mm1t21mmmm20t1mmmm0mmt120mm0mm0mm120mtm1mm0mm0mm21mt0mtmmtt0mmmm11mt20mm0mtm1mmtt20mm0mmmmt120m1mm0mm0mmtt20mm0m1mmmmmutttttmmt12tm1mmmm1t21mmm21mm1mmtmmtt1t21mm1mmmtmm12tm1mm1mmmt12t1mmm1mtmmtmm12tm1mm1mm2mmtt12t1mm1mmt1mm1mmt1mm1mm12t1mtmm11mmtmmt1mm1mmt12mmm12mmmt12t1tm2mm20mmm121mmm20mm0mmt1tmm0mm1tmm0mmt12tmmmm120mmmm12t12t1mm1mmtmm02mm2tmmm12t1mm1mmttmm1m0mm20tmmtm1mmt0mm10mmm1t2tmmm21mmtmmt20mmm201mmm0mmt120tmmm0mm0mm1201mmtmm0mtmm0mmtt1t21tt21m0mm1m0mm212mm0m2mm1m0mm2t1m0m2mm1tmm0m2mm1m0mtmmt02t1mm1mm1mm21mmt1mmm20t1mm10mmm1tm2mmm01tmmtmm1tmmtmm1t21mtmmtm1mm21mtm0mm1m0mmt201mm1mm0mm02tmm1mm21mmtmm2t121m0mt2mm2mm1m0mtm2mmt20m12mmm0m12mmm0m212mmm1m2mm1m0m21ttmmtttmmmmt0mmttmmmt10mmmtttttt1mmmmmmmm1t2t1m0mm1m0mm1m0mmmt20mt1mm1mm0m1mtmm20m1tmtmm2tmmm0m1tmtmmtmmt2t0tm2mm1mm0t1mm1mm12mmm1t02mm1mm01mm1mmt02mm2mm01mm1mm12t0mt2mm1mm0mt2m1mmtttttt2mmmmmmmmt0m1tmm2mm0m12mmtmtmmt0mtm1mm0mt1mmtttttt1mmmmmmmmmmtttttttt12mmmmmmmt1mm1tmmmtt1tmmm12tmmmmt12tmmtmmm12mm1mmtt1t2mm2mmtm2mm12t1mm1mmt1mm1mmt1mm2mmt12t1mm12mmm1tmmtmm1tm2mmm12t12mm2mm12tmmm02mmmt12mm0mm12mm2mmt12mmm20mm1mmtt1t21t2t1mm1mmm21m0mm1mmt20mm0mm02t1mmmtmm2tm1mm1mm12tm1mmtm1mmt20mmm201mmm0mm21t20mm1mmmt0m2tm1mm1mm0m212mmm1mmt120mm0mm20mm0mm1m20mm0mmt1t20mmm20mmtmmtm0mm2t10mmm0m1mmt10mm0mm10mm0mmmmtttttmt0tmtmmtmm0mmtt010mmm1m0mm0mm0tm10mmmtmmtt0t01mmm01t0mm0m1mmm101mmmmtmm010mmm0mm0t10tmmm0tmmm10mm0mmt0mm01mmmtt0t10mmm10tmmm0mmt0mm01mmm0t10t1mmm1mm01mmm1001mm1mm0mm0tmmtmmt01mmm01tmmtmmm0t1t010tmmmtm0mm10mmtm0mm010tmmtmm0tmmtmm10tmmmtmm0t1tmmm10mmtmmttm1mm10mmm1t010tm10mmmt1mmm0mtm1mm1t0m1mm010tmmmmm0mtmm001ttmmtm10mmmt1mmt0m1mmm1t10mtmm0mm10mmmtm10mmm1t01mm1mm01mm1mm0t1tmmm0mmtm1mm0t0t1mm1mm1mm1t01mmm01m0mmmt0mm0mmt1tm0tmmm0mm01tmmtmm1mmtt01tmmtmmm11mm00mm1mm01t1tmm0mmt1mm0mmttm10mmmt1mmmt1mmt0mmmtmm"
theorem cC066 : scC06.run [] [] tC066 nC066 = true := by decide +kernel

noncomputable def tC067 : Tr := srch% scC06 nC067 "suttttmtmmtttt2m1mmmmtm1mmtt1mmmtm1mmtttt1mm1mm12tmmm0mmt2mt1mm0mm1mmtttm1mmt2m1mm1mmt02mmm1mmtttt2m1mm12tmmm0mmt12tmmm0mm2tmm1m0mmtt12tm2mmtm1mm0tm1mmtmm12t2m1mm2m1m0mmt1mm21mmm0t1mm02mmmtm2mmt12t2m1mm2m1mm12mmtm0mm012mmmt2mm2mm121t2mm2mmt0mm0mmt12mm20mmm21m0m1mm1mm02t0mmmt0mm10mmm2mtm1mmtt2tt2tm0mm1m00mmm1m0mtmmt1m0mmmt1t1m20m1mmm0mm0t10mm0mm0m12mmmt12mm0mm1m0mm1t21m0mtmm1m0m2mmm0t0m2mmmt12tm1mmm00mmm22mm1m0mm1mt0mt12tm1mmm0mm2ttt1mmmmm1tmmm0mt1m0mtm1mmt2m1m0mmmmttttttttq0;mmmmtmmtttt1mmmmmtmmttttmmt2mm1mmt2m0mmmtt1mmt1mmmt2mm1mmtttt1mm1mmt1mm12mmmt2tmmt01mmm1m0mm1t2tmm2mm2m1mm0tmmtm2mmtt1t2t1mm2mmt21mmm2mmt2m1mmmt0tmm1mm0m1mmt1m0m1mm1m0m1mmmp0;uttttttttq1;mmmmtmmtttt0mmmmmtmmttttmmt2mm0mmt2m1mmmtt0mmt0mmmt2mm0mmtttt0mm0mmt01mmm02m1mmmt2tmmt1m0mm01mmm0t2tmm12mmm2m10mmmtm2mmtt0t2t0mm2mm1t21mmm2mmtmmt2m10mmmmt0mm0tmmmt0m0mm0m0mmmttuttmtmmttmmmtmmttmtmmttmmmtttmmtmmtt2mmt2mmmt2mm0mmtttt2mm2m1mmt2m1mm2m1mmtt2m1mm2tmm1tmm0mmt2t2mm2mm1m0tmm2mm22mm1t1mm1mm0tmmtmmttt12ttmmmtmm0tm2mmtm2mm0t22m1mm121mmm0mmmtm2mm1mt0mt2mm2mm0m2mmmutttttttt12mq2;mmmmmtm1tmmmtt1mm12mmmt12mmm2tmm1mmttt12mmm12ttmmmtmmm12tmtmmtmtmmtmmt12t1mm1mmtmmtmm12t02mmm1mmt1mm0mmtmmttt12t12mmm02m1mmmt1mm1m0mmt0mm0mm12t12tmmm0mm12tm0mm0mm0mmt12mm0mm012mm2mm2mmt02mm2mm02mm2mmt12t012t0mmmt2mmmtm2mmtmm1t22mm1mmm0t2mmm2mmt012tmmtmm2tmmm2tmmm0t121mmm2mmm20mmmt02mm2m1mm20m0mm0m1mm121m0mttmmtt1mmmmt1m0m21mmtm0mmtt1m0m2mmmmt20mtm2mm0m1mmtt0m2mmmmmtttttmtmt12tmmmmmttmmt1mmtmmtt12mmmt12mmmmt12mmm1mmttt12mmm12mmm12tmtmmtmtmmtmmtt121mmmm120mmmm12t1mm01mmmt21mmm1mmtm0mmttt2t1mm12mmm1t20mm1mm1m2mmt0mm01mmm12t12mtmm0mm12t0mm1mmtm2mm0tmmtmmt12mm02mmm21tmm0mm1m0mmt12mmm20mm10mmmt12t12t1mmmt1mmm0tmmtmm1t2m1mmm0t2mmmt2mm2m1mmt012t2mmmm2mm2tmmtmm1t2m1mmm20t1mmm1mm0tmmmt20mm10mm0mm20mtm0mm0tmm1mm12t2m0m1mmtt1m0m2mmmm2t1m0mmtt1m0mmmmt0mtmmtt1m0mmmmt20mm10mm0m2mmtt20mm10mm0mmmmmutttttttt12mmmmmmmtm1tmmmttt1mmm12mmmt12tmmtmmm12tmmmmtt1t2mm2mmtmm12t1mm1mmtmmtm1mmt121tm2mmtm2mmt1mm1mm2tmmtm1mm12t12mm2mm12tmmm2tmm0mmt12mmm12mm2mmt2m1mm2m1mmtt1t2t12t0mm0mmm02mm2mm120mm0mm20tmmtmm0m1mm12tm0mmtm0mmt2mm20mm0mm21t21m0mm0mmmt2t0mm0mm0mm20m1tmtmmm0m1mm1t21mm1mmmt20mm0mm20m1mm0mmt2t0mm0mm1t0mm0mmtmm2t0m2mm0m2mm1t0mm0mmtm0mmmmtttttmt1mmtmmt1mmt1mmmtt1tmmm12tmmmmt12tmmmm12mmmtt12tmtmmtm1mmtm2mm1t21mmm21mm1mmtmmt12t1mm1m2mmt1mm1mmt2mm2m1mm12t1t2mm2mm2mm121mmm20mmmt11mm2mm12mm2mmt12mmm20mm1mmttt121t2tm1mmtmm21m0mm1m0mmt20mmt0mmm20tmmm0mm1t2tmm1mm21mtmmtmmt20mmm2t0mmm0mmt20mm1mm20mm10mmm121t21mtm0mmt1mm1mmmtt20mm0m1mm20mm0mm20m1mm0m1tmmm1t21mmtmmmt0m2mm20mtmm0mm2t0m2mm0mtmttmmmt10mm0mm10m2mmtmtmmmmtttttmtt01m0t1m0mmt101mmm010mtmtmmm10tmtmmm0t1mmtt1mmmmtmtmmmtmt1m01mmmmm0mmmt0tmmtmm0tmmtmtmmt0t1tmmm10mmmtmm0t1tm0mm0tmmm1m0mmtm0mmtt0t1m0mm10mm0mmtm1mm01t0mm01mm1mmt0mm0mmt1mm1mm0t1t0t1mm1mmtmm010mm0mm10mmmt01mmm0tm1mmtmm10t10tmmtmm0tmmm10t1tmmmmtmmt0tmmm01mmmt1tm0mmtm0mm1tm0mmt0mm0mm0t1tmm0mmt1m0mm1m0mmt1mm1tmm0mmt1tmm0tmmtmm1t1mmt1mm1mm0t10mmmtmmtmmtmmttttttttt0q3;q3;0mmmmmmttmmtmmttm0tmtmmmtm0mmtt0tm0mmm0t0t0mmtmmmt0mm0mmtm0mmt0t0t0mtmmtm0mtm0mmtm00mmm0ttm00mtmtm0mtm0tm00mmmmmtttt00m0m0s0m0mm0m0mmmtmt00s0m0mm0m0mmmmmmmmmm00mmm00t00mmmttmmmmtmmt0tmmm0tmmmtt00t0mtm0mmmm0mmmmm"
theorem cC067 : scC06.run [nC066] [qC062, qC063, qC064, qC068] tC067 nC067 = true := by decide +kernel

end AK
