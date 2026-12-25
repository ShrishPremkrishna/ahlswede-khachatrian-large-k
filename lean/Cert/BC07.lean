import AK.Boxes
import Cert.RC070
import Cert.RC071
import Cert.RC072
import Cert.RC073
import Cert.TC071

/-! # Box C07: biases from 0.3750000 to 0.3800000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC07 : RunsG tabC07 20736 bdC07 brC07 10 where
  half := halfC07
  bd := bdcC07
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC07⟩
  small := smallC07
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC071⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC072⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC073⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC074⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC075⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC076⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC077⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC078⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC079⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC0710⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC0711⟩
    exact ⟨110, 7, by omega, by omega, rowsC0712⟩
  len := lenC07
  cant := cantC07
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC07⟩
  fits := fitsC07
  pos := posC07

theorem hC07 : nth scC07.h 0 = 0 := by decide +kernel

theorem pC070 : scC07.TieOK qC070 := PB.run_ok hC07 (List.forall_mem_nil _) rC070
theorem pC071 : scC07.TieOK qC071 := PB.run_ok hC07 (List.forall_mem_nil _) rC071
theorem pC072 : scC07.TieOK qC072 := PB.run_ok hC07 (List.forall_mem_nil _) rC072
theorem pC073 : scC07.TieOK qC073 := PB.run_ok hC07 (List.forall_mem_nil _) rC073
theorem pC074 : scC07.TieOK qC074 := PB.run_ok hC07 (List.forall_mem_nil _) rC074
theorem pC075 : scC07.TieOK qC075 := PB.run_ok hC07 (List.forall_mem_nil _) rC075
theorem pC076 : scC07.TieOK qC076 := PB.run_ok hC07 (List.forall_mem_cons.2 ⟨pC073, List.forall_mem_cons.2 ⟨pC074, List.forall_mem_cons.2 ⟨pC075, List.forall_mem_nil _⟩⟩⟩) rC076
theorem pC077 : scC07.TieOK qC077 := PB.run_ok hC07 (List.forall_mem_nil _) rC077
theorem pC078 : scC07.TieOK qC078 := PB.run_ok hC07 (List.forall_mem_nil _) rC078
theorem pC079 : scC07.TieOK qC079 := PB.run_ok hC07 (List.forall_mem_nil _) rC079
theorem pC0710 : scC07.TieOK qC0710 := PB.run_ok hC07 (List.forall_mem_nil _) rC0710
theorem pC0711 : scC07.TieOK qC0711 := PB.run_ok hC07 (List.forall_mem_nil _) rC0711
theorem pC0712 : scC07.TieOK qC0712 := PB.run_ok hC07 (List.forall_mem_nil _) rC0712
theorem pC0713 : scC07.TieOK qC0713 := PB.run_ok hC07 (List.forall_mem_nil _) rC0713
theorem pC0714 : scC07.TieOK qC0714 := PB.run_ok hC07 (List.forall_mem_nil _) rC0714
theorem pC0715 : scC07.TieOK qC0715 := PB.run_ok hC07 (List.forall_mem_nil _) rC0715
theorem pC0716 : scC07.TieOK qC0716 := PB.run_ok hC07 (List.forall_mem_nil _) rC0716
theorem pC0717 : scC07.TieOK qC0717 := PB.run_ok hC07 (List.forall_mem_nil _) rC0717
theorem pC0718 : scC07.TieOK qC0718 := PB.run_ok hC07 (List.forall_mem_nil _) rC0718
theorem pC0719 : scC07.TieOK qC0719 := PB.run_ok hC07 (List.forall_mem_nil _) rC0719
theorem pC0720 : scC07.TieOK qC0720 := PB.run_ok hC07 (List.forall_mem_nil _) rC0720
theorem pC0721 : scC07.TieOK qC0721 := PB.run_ok hC07 (List.forall_mem_nil _) rC0721
theorem pC0722 : scC07.TieOK qC0722 := PB.run_ok hC07 (List.forall_mem_nil _) rC0722
theorem pC0723 : scC07.TieOK qC0723 := PB.run_ok hC07 (List.forall_mem_nil _) rC0723
theorem pC0724 : scC07.TieOK qC0724 := PB.run_ok hC07 (List.forall_mem_nil _) rC0724
theorem pC0725 : scC07.TieOK qC0725 := PB.run_ok hC07 (List.forall_mem_nil _) rC0725
theorem pC0726 : scC07.TieOK qC0726 := PB.run_ok hC07 (List.forall_mem_nil _) rC0726
theorem pC0727 : scC07.TieOK qC0727 := PB.run_ok hC07 (List.forall_mem_nil _) rC0727
theorem pC0728 : scC07.TieOK qC0728 := PB.run_ok hC07 (List.forall_mem_nil _) rC0728
theorem pC0729 : scC07.TieOK qC0729 := PB.run_ok hC07 (List.forall_mem_nil _) rC0729
theorem pC0730 : scC07.TieOK qC0730 := PB.run_ok hC07 (List.forall_mem_nil _) rC0730
theorem pC0731 : scC07.TieOK qC0731 := PB.run_ok hC07 (List.forall_mem_nil _) rC0731
theorem pC0732 : scC07.TieOK qC0732 := PB.run_ok hC07 (List.forall_mem_nil _) rC0732
theorem pC0733 : scC07.TieOK qC0733 := PB.run_ok hC07 (List.forall_mem_nil _) rC0733
theorem pC0734 : scC07.TieOK qC0734 := PB.run_ok hC07 (List.forall_mem_nil _) rC0734
theorem pC0735 : scC07.TieOK qC0735 := PB.run_ok hC07 (List.forall_mem_nil _) rC0735
theorem pC0736 : scC07.TieOK qC0736 := PB.run_ok hC07 (List.forall_mem_nil _) rC0736
theorem pC0737 : scC07.TieOK qC0737 := PB.run_ok hC07 (List.forall_mem_nil _) rC0737
theorem pC0738 : scC07.TieOK qC0738 := PB.run_ok hC07 (List.forall_mem_nil _) rC0738
theorem pC0739 : scC07.TieOK qC0739 := PB.run_ok hC07 (List.forall_mem_nil _) rC0739
theorem pC0740 : scC07.TieOK qC0740 := PB.run_ok hC07 (List.forall_mem_nil _) rC0740
theorem pC0741 : scC07.TieOK qC0741 := PB.run_ok hC07 (List.forall_mem_nil _) rC0741
theorem pC0742 : scC07.TieOK qC0742 := PB.run_ok hC07 (List.forall_mem_nil _) rC0742
theorem pC0743 : scC07.TieOK qC0743 := PB.run_ok hC07 (List.forall_mem_nil _) rC0743
theorem pC0744 : scC07.TieOK qC0744 := PB.run_ok hC07 (List.forall_mem_nil _) rC0744
theorem pC0745 : scC07.TieOK qC0745 := PB.run_ok hC07 (List.forall_mem_nil _) rC0745
theorem pC0746 : scC07.TieOK qC0746 := PB.run_ok hC07 (List.forall_mem_nil _) rC0746
theorem pC0747 : scC07.TieOK qC0747 := PB.run_ok hC07 (List.forall_mem_nil _) rC0747
theorem pC0748 : scC07.TieOK qC0748 := PB.run_ok hC07 (List.forall_mem_nil _) rC0748
theorem pC0749 : scC07.TieOK qC0749 := PB.run_ok hC07 (List.forall_mem_nil _) rC0749
theorem pC0750 : scC07.TieOK qC0750 := PB.run_ok hC07 (List.forall_mem_nil _) rC0750
theorem kC070 : scC07.Cl nC070 := SB.run_ok hC07 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC070, List.forall_mem_nil _⟩) cC070
theorem kC071 : scC07.Cl nC071 := SB.run_ok hC07 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC077, List.forall_mem_cons.2 ⟨pC078, List.forall_mem_cons.2 ⟨pC079, List.forall_mem_cons.2 ⟨pC0710, List.forall_mem_cons.2 ⟨pC0711, List.forall_mem_cons.2 ⟨pC0712, List.forall_mem_cons.2 ⟨pC0713, List.forall_mem_cons.2 ⟨pC0714, List.forall_mem_cons.2 ⟨pC0715, List.forall_mem_cons.2 ⟨pC0716, List.forall_mem_cons.2 ⟨pC0717, List.forall_mem_cons.2 ⟨pC0718, List.forall_mem_cons.2 ⟨pC0719, List.forall_mem_cons.2 ⟨pC0720, List.forall_mem_cons.2 ⟨pC0721, List.forall_mem_cons.2 ⟨pC0722, List.forall_mem_cons.2 ⟨pC0723, List.forall_mem_cons.2 ⟨pC0724, List.forall_mem_cons.2 ⟨pC0725, List.forall_mem_cons.2 ⟨pC0726, List.forall_mem_cons.2 ⟨pC0727, List.forall_mem_cons.2 ⟨pC0728, List.forall_mem_cons.2 ⟨pC0729, List.forall_mem_cons.2 ⟨pC0730, List.forall_mem_cons.2 ⟨pC0731, List.forall_mem_cons.2 ⟨pC0732, List.forall_mem_cons.2 ⟨pC0733, List.forall_mem_cons.2 ⟨pC0734, List.forall_mem_cons.2 ⟨pC0735, List.forall_mem_cons.2 ⟨pC0736, List.forall_mem_cons.2 ⟨pC0737, List.forall_mem_cons.2 ⟨pC0738, List.forall_mem_cons.2 ⟨pC0739, List.forall_mem_cons.2 ⟨pC0740, List.forall_mem_cons.2 ⟨pC0741, List.forall_mem_cons.2 ⟨pC0742, List.forall_mem_cons.2 ⟨pC0743, List.forall_mem_cons.2 ⟨pC0744, List.forall_mem_cons.2 ⟨pC0745, List.forall_mem_cons.2 ⟨pC0746, List.forall_mem_cons.2 ⟨pC0747, List.forall_mem_cons.2 ⟨pC0748, List.forall_mem_cons.2 ⟨pC0749, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC071
theorem kC072 : scC07.Cl (root true 36) := SB.run_ok hC07 (List.forall_mem_cons.2 ⟨kC070, List.forall_mem_cons.2 ⟨kC071, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC071, List.forall_mem_cons.2 ⟨pC072, List.forall_mem_cons.2 ⟨pC076, List.forall_mem_nil _⟩⟩⟩) cC072
theorem kC073 : scC07.Cl (root false 36) := SB.run_ok hC07 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0750, List.forall_mem_nil _⟩) cC073

/-- **Box C07.** -/
theorem boxC07 : BoxOK 412316860416 417814418555 0 :=
  runsC07.box (C := scC07) (x := 417814418555) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC07.top 20736 36 92 = true by decide +kernel) kC072 kC073

end AK
