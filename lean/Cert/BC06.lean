import AK.Boxes
import Cert.RC060
import Cert.RC061
import Cert.RC062
import Cert.RC063
import Cert.TC061
import Cert.TC062

/-! # Box C06: biases from 0.3700000 to 0.3750000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC06 : RunsG tabC06 20276 bdC06 brC06 10 where
  half := halfC06
  bd := bdcC06
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC06⟩
  small := smallC06
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC061⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC062⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC063⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC064⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC065⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC066⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC067⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC068⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC069⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC0610⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC0611⟩
    exact ⟨110, 7, by omega, by omega, rowsC0612⟩
  len := lenC06
  cant := cantC06
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC06⟩
  fits := fitsC06
  pos := posC06

theorem hC06 : nth scC06.h 0 = 0 := by decide +kernel

theorem pC060 : scC06.TieOK qC060 := PB.run_ok hC06 (List.forall_mem_nil _) rC060
theorem pC061 : scC06.TieOK qC061 := PB.run_ok hC06 (List.forall_mem_nil _) rC061
theorem pC062 : scC06.TieOK qC062 := PB.run_ok hC06 (List.forall_mem_nil _) rC062
theorem pC063 : scC06.TieOK qC063 := PB.run_ok hC06 (List.forall_mem_nil _) rC063
theorem pC064 : scC06.TieOK qC064 := PB.run_ok hC06 (List.forall_mem_nil _) rC064
theorem pC065 : scC06.TieOK qC065 := PB.run_ok hC06 (List.forall_mem_nil _) rC065
theorem pC066 : scC06.TieOK qC066 := PB.run_ok hC06 (List.forall_mem_nil _) rC066
theorem pC067 : scC06.TieOK qC067 := PB.run_ok hC06 (List.forall_mem_nil _) rC067
theorem pC068 : scC06.TieOK qC068 := PB.run_ok hC06 (List.forall_mem_cons.2 ⟨pC065, List.forall_mem_cons.2 ⟨pC066, List.forall_mem_cons.2 ⟨pC067, List.forall_mem_nil _⟩⟩⟩) rC068
theorem pC069 : scC06.TieOK qC069 := PB.run_ok hC06 (List.forall_mem_nil _) rC069
theorem pC0610 : scC06.TieOK qC0610 := PB.run_ok hC06 (List.forall_mem_nil _) rC0610
theorem pC0611 : scC06.TieOK qC0611 := PB.run_ok hC06 (List.forall_mem_nil _) rC0611
theorem pC0612 : scC06.TieOK qC0612 := PB.run_ok hC06 (List.forall_mem_nil _) rC0612
theorem pC0613 : scC06.TieOK qC0613 := PB.run_ok hC06 (List.forall_mem_nil _) rC0613
theorem pC0614 : scC06.TieOK qC0614 := PB.run_ok hC06 (List.forall_mem_nil _) rC0614
theorem pC0615 : scC06.TieOK qC0615 := PB.run_ok hC06 (List.forall_mem_nil _) rC0615
theorem pC0616 : scC06.TieOK qC0616 := PB.run_ok hC06 (List.forall_mem_nil _) rC0616
theorem pC0617 : scC06.TieOK qC0617 := PB.run_ok hC06 (List.forall_mem_nil _) rC0617
theorem pC0618 : scC06.TieOK qC0618 := PB.run_ok hC06 (List.forall_mem_nil _) rC0618
theorem pC0619 : scC06.TieOK qC0619 := PB.run_ok hC06 (List.forall_mem_nil _) rC0619
theorem pC0620 : scC06.TieOK qC0620 := PB.run_ok hC06 (List.forall_mem_nil _) rC0620
theorem pC0621 : scC06.TieOK qC0621 := PB.run_ok hC06 (List.forall_mem_nil _) rC0621
theorem pC0622 : scC06.TieOK qC0622 := PB.run_ok hC06 (List.forall_mem_nil _) rC0622
theorem pC0623 : scC06.TieOK qC0623 := PB.run_ok hC06 (List.forall_mem_nil _) rC0623
theorem pC0624 : scC06.TieOK qC0624 := PB.run_ok hC06 (List.forall_mem_nil _) rC0624
theorem pC0625 : scC06.TieOK qC0625 := PB.run_ok hC06 (List.forall_mem_nil _) rC0625
theorem pC0626 : scC06.TieOK qC0626 := PB.run_ok hC06 (List.forall_mem_nil _) rC0626
theorem pC0627 : scC06.TieOK qC0627 := PB.run_ok hC06 (List.forall_mem_nil _) rC0627
theorem pC0628 : scC06.TieOK qC0628 := PB.run_ok hC06 (List.forall_mem_nil _) rC0628
theorem pC0629 : scC06.TieOK qC0629 := PB.run_ok hC06 (List.forall_mem_nil _) rC0629
theorem pC0630 : scC06.TieOK qC0630 := PB.run_ok hC06 (List.forall_mem_nil _) rC0630
theorem pC0631 : scC06.TieOK qC0631 := PB.run_ok hC06 (List.forall_mem_nil _) rC0631
theorem pC0632 : scC06.TieOK qC0632 := PB.run_ok hC06 (List.forall_mem_nil _) rC0632
theorem pC0633 : scC06.TieOK qC0633 := PB.run_ok hC06 (List.forall_mem_nil _) rC0633
theorem pC0634 : scC06.TieOK qC0634 := PB.run_ok hC06 (List.forall_mem_nil _) rC0634
theorem pC0635 : scC06.TieOK qC0635 := PB.run_ok hC06 (List.forall_mem_nil _) rC0635
theorem pC0636 : scC06.TieOK qC0636 := PB.run_ok hC06 (List.forall_mem_nil _) rC0636
theorem pC0637 : scC06.TieOK qC0637 := PB.run_ok hC06 (List.forall_mem_nil _) rC0637
theorem pC0638 : scC06.TieOK qC0638 := PB.run_ok hC06 (List.forall_mem_nil _) rC0638
theorem pC0639 : scC06.TieOK qC0639 := PB.run_ok hC06 (List.forall_mem_nil _) rC0639
theorem pC0640 : scC06.TieOK qC0640 := PB.run_ok hC06 (List.forall_mem_nil _) rC0640
theorem pC0641 : scC06.TieOK qC0641 := PB.run_ok hC06 (List.forall_mem_nil _) rC0641
theorem pC0642 : scC06.TieOK qC0642 := PB.run_ok hC06 (List.forall_mem_nil _) rC0642
theorem pC0643 : scC06.TieOK qC0643 := PB.run_ok hC06 (List.forall_mem_nil _) rC0643
theorem pC0644 : scC06.TieOK qC0644 := PB.run_ok hC06 (List.forall_mem_nil _) rC0644
theorem pC0645 : scC06.TieOK qC0645 := PB.run_ok hC06 (List.forall_mem_nil _) rC0645
theorem pC0646 : scC06.TieOK qC0646 := PB.run_ok hC06 (List.forall_mem_nil _) rC0646
theorem pC0647 : scC06.TieOK qC0647 := PB.run_ok hC06 (List.forall_mem_nil _) rC0647
theorem pC0648 : scC06.TieOK qC0648 := PB.run_ok hC06 (List.forall_mem_nil _) rC0648
theorem pC0649 : scC06.TieOK qC0649 := PB.run_ok hC06 (List.forall_mem_nil _) rC0649
theorem pC0650 : scC06.TieOK qC0650 := PB.run_ok hC06 (List.forall_mem_nil _) rC0650
theorem pC0651 : scC06.TieOK qC0651 := PB.run_ok hC06 (List.forall_mem_nil _) rC0651
theorem pC0652 : scC06.TieOK qC0652 := PB.run_ok hC06 (List.forall_mem_nil _) rC0652
theorem pC0653 : scC06.TieOK qC0653 := PB.run_ok hC06 (List.forall_mem_nil _) rC0653
theorem pC0654 : scC06.TieOK qC0654 := PB.run_ok hC06 (List.forall_mem_nil _) rC0654
theorem pC0655 : scC06.TieOK qC0655 := PB.run_ok hC06 (List.forall_mem_nil _) rC0655
theorem pC0656 : scC06.TieOK qC0656 := PB.run_ok hC06 (List.forall_mem_nil _) rC0656
theorem pC0657 : scC06.TieOK qC0657 := PB.run_ok hC06 (List.forall_mem_nil _) rC0657
theorem pC0658 : scC06.TieOK qC0658 := PB.run_ok hC06 (List.forall_mem_nil _) rC0658
theorem pC0659 : scC06.TieOK qC0659 := PB.run_ok hC06 (List.forall_mem_nil _) rC0659
theorem pC0660 : scC06.TieOK qC0660 := PB.run_ok hC06 (List.forall_mem_nil _) rC0660
theorem pC0661 : scC06.TieOK qC0661 := PB.run_ok hC06 (List.forall_mem_nil _) rC0661
theorem pC0662 : scC06.TieOK qC0662 := PB.run_ok hC06 (List.forall_mem_nil _) rC0662
theorem pC0663 : scC06.TieOK qC0663 := PB.run_ok hC06 (List.forall_mem_nil _) rC0663
theorem pC0664 : scC06.TieOK qC0664 := PB.run_ok hC06 (List.forall_mem_cons.2 ⟨pC0663, List.forall_mem_nil _⟩) rC0664
theorem pC0665 : scC06.TieOK qC0665 := PB.run_ok hC06 (List.forall_mem_nil _) rC0665
theorem pC0666 : scC06.TieOK qC0666 := PB.run_ok hC06 (List.forall_mem_nil _) rC0666
theorem pC0667 : scC06.TieOK qC0667 := PB.run_ok hC06 (List.forall_mem_nil _) rC0667
theorem pC0668 : scC06.TieOK qC0668 := PB.run_ok hC06 (List.forall_mem_nil _) rC0668
theorem pC0669 : scC06.TieOK qC0669 := PB.run_ok hC06 (List.forall_mem_nil _) rC0669
theorem kC060 : scC06.Cl nC060 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_nil _) cC060
theorem kC061 : scC06.Cl nC061 := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC060, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC061
theorem kC062 : scC06.Cl nC062 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_nil _) cC062
theorem kC063 : scC06.Cl nC063 := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC061, List.forall_mem_cons.2 ⟨kC062, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC063
theorem kC064 : scC06.Cl nC064 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_nil _) cC064
theorem kC065 : scC06.Cl nC065 := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC063, List.forall_mem_cons.2 ⟨kC064, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC060, List.forall_mem_cons.2 ⟨pC061, List.forall_mem_nil _⟩⟩) cC065
theorem kC066 : scC06.Cl nC066 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_nil _) cC066
theorem kC067 : scC06.Cl nC067 := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC066, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC062, List.forall_mem_cons.2 ⟨pC063, List.forall_mem_cons.2 ⟨pC064, List.forall_mem_cons.2 ⟨pC068, List.forall_mem_nil _⟩⟩⟩⟩) cC067
theorem kC068 : scC06.Cl nC068 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_nil _) cC068
theorem kC069 : scC06.Cl nC069 := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC068, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC069
theorem kC0610 : scC06.Cl nC0610 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC069, List.forall_mem_cons.2 ⟨pC0610, List.forall_mem_cons.2 ⟨pC0611, List.forall_mem_cons.2 ⟨pC0612, List.forall_mem_cons.2 ⟨pC0613, List.forall_mem_cons.2 ⟨pC0614, List.forall_mem_cons.2 ⟨pC0615, List.forall_mem_cons.2 ⟨pC0616, List.forall_mem_cons.2 ⟨pC0617, List.forall_mem_cons.2 ⟨pC0618, List.forall_mem_cons.2 ⟨pC0619, List.forall_mem_cons.2 ⟨pC0620, List.forall_mem_cons.2 ⟨pC0621, List.forall_mem_cons.2 ⟨pC0622, List.forall_mem_cons.2 ⟨pC0623, List.forall_mem_cons.2 ⟨pC0624, List.forall_mem_cons.2 ⟨pC0625, List.forall_mem_cons.2 ⟨pC0626, List.forall_mem_cons.2 ⟨pC0627, List.forall_mem_cons.2 ⟨pC0628, List.forall_mem_cons.2 ⟨pC0629, List.forall_mem_cons.2 ⟨pC0630, List.forall_mem_cons.2 ⟨pC0631, List.forall_mem_cons.2 ⟨pC0632, List.forall_mem_cons.2 ⟨pC0633, List.forall_mem_cons.2 ⟨pC0634, List.forall_mem_cons.2 ⟨pC0635, List.forall_mem_cons.2 ⟨pC0636, List.forall_mem_cons.2 ⟨pC0637, List.forall_mem_cons.2 ⟨pC0638, List.forall_mem_cons.2 ⟨pC0639, List.forall_mem_cons.2 ⟨pC0640, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC0610
theorem kC0611 : scC06.Cl nC0611 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0641, List.forall_mem_cons.2 ⟨pC0642, List.forall_mem_cons.2 ⟨pC0643, List.forall_mem_cons.2 ⟨pC0644, List.forall_mem_cons.2 ⟨pC0645, List.forall_mem_cons.2 ⟨pC0646, List.forall_mem_cons.2 ⟨pC0647, List.forall_mem_cons.2 ⟨pC0648, List.forall_mem_cons.2 ⟨pC0649, List.forall_mem_cons.2 ⟨pC0650, List.forall_mem_cons.2 ⟨pC0651, List.forall_mem_cons.2 ⟨pC0652, List.forall_mem_cons.2 ⟨pC0653, List.forall_mem_cons.2 ⟨pC0654, List.forall_mem_cons.2 ⟨pC0655, List.forall_mem_cons.2 ⟨pC0656, List.forall_mem_cons.2 ⟨pC0657, List.forall_mem_cons.2 ⟨pC0658, List.forall_mem_cons.2 ⟨pC0659, List.forall_mem_cons.2 ⟨pC0660, List.forall_mem_cons.2 ⟨pC0661, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC0611
theorem kC0612 : scC06.Cl (root true 36) := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC065, List.forall_mem_cons.2 ⟨kC067, List.forall_mem_cons.2 ⟨kC069, List.forall_mem_cons.2 ⟨kC0610, List.forall_mem_cons.2 ⟨kC0611, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC0612
theorem kC0613 : scC06.Cl nC0613 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0666, List.forall_mem_cons.2 ⟨pC0667, List.forall_mem_nil _⟩⟩) cC0613
theorem kC0614 : scC06.Cl nC0614 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0668, List.forall_mem_cons.2 ⟨pC0669, List.forall_mem_nil _⟩⟩) cC0614
theorem kC0615 : scC06.Cl nC0615 := SB.run_ok hC06 (List.forall_mem_nil _) (List.forall_mem_nil _) cC0615
theorem kC0616 : scC06.Cl (root false 36) := SB.run_ok hC06 (List.forall_mem_cons.2 ⟨kC0613, List.forall_mem_cons.2 ⟨kC0614, List.forall_mem_cons.2 ⟨kC0615, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC0662, List.forall_mem_cons.2 ⟨pC0664, List.forall_mem_cons.2 ⟨pC0665, List.forall_mem_nil _⟩⟩⟩) cC0616

/-- **Box C06.** -/
theorem boxC06 : BoxOK 406819302277 412316860416 0 :=
  runsC06.box (C := scC06) (x := 412316860416) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC06.top 20276 36 92 = true by decide +kernel) kC0612 kC0616

end AK
