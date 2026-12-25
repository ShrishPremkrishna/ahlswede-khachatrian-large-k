import AK.Boxes
import Cert.RC080
import Cert.RC081
import Cert.RC082
import Cert.RC083
import Cert.TC081

/-! # Box C08: biases from 0.3800000 to 0.3840000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC08 : RunsG tabC08 21198 bdC08 brC08 10 where
  half := halfC08
  bd := bdcC08
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC08⟩
  small := smallC08
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC081⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC082⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC083⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC084⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC085⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC086⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC087⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC088⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC089⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC0810⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC0811⟩
    exact ⟨110, 7, by omega, by omega, rowsC0812⟩
  len := lenC08
  cant := cantC08
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC08⟩
  fits := fitsC08
  pos := posC08

theorem hC08 : nth scC08.h 0 = 0 := by decide +kernel

theorem pC080 : scC08.TieOK qC080 := PB.run_ok hC08 (List.forall_mem_nil _) rC080
theorem pC081 : scC08.TieOK qC081 := PB.run_ok hC08 (List.forall_mem_cons.2 ⟨pC080, List.forall_mem_nil _⟩) rC081
theorem pC082 : scC08.TieOK qC082 := PB.run_ok hC08 (List.forall_mem_nil _) rC082
theorem pC083 : scC08.TieOK qC083 := PB.run_ok hC08 (List.forall_mem_nil _) rC083
theorem pC084 : scC08.TieOK qC084 := PB.run_ok hC08 (List.forall_mem_cons.2 ⟨pC083, List.forall_mem_nil _⟩) rC084
theorem pC085 : scC08.TieOK qC085 := PB.run_ok hC08 (List.forall_mem_nil _) rC085
theorem pC086 : scC08.TieOK qC086 := PB.run_ok hC08 (List.forall_mem_nil _) rC086
theorem pC087 : scC08.TieOK qC087 := PB.run_ok hC08 (List.forall_mem_nil _) rC087
theorem pC088 : scC08.TieOK qC088 := PB.run_ok hC08 (List.forall_mem_nil _) rC088
theorem pC089 : scC08.TieOK qC089 := PB.run_ok hC08 (List.forall_mem_nil _) rC089
theorem pC0810 : scC08.TieOK qC0810 := PB.run_ok hC08 (List.forall_mem_cons.2 ⟨pC087, List.forall_mem_cons.2 ⟨pC088, List.forall_mem_cons.2 ⟨pC089, List.forall_mem_nil _⟩⟩⟩) rC0810
theorem pC0811 : scC08.TieOK qC0811 := PB.run_ok hC08 (List.forall_mem_nil _) rC0811
theorem pC0812 : scC08.TieOK qC0812 := PB.run_ok hC08 (List.forall_mem_nil _) rC0812
theorem pC0813 : scC08.TieOK qC0813 := PB.run_ok hC08 (List.forall_mem_nil _) rC0813
theorem pC0814 : scC08.TieOK qC0814 := PB.run_ok hC08 (List.forall_mem_nil _) rC0814
theorem pC0815 : scC08.TieOK qC0815 := PB.run_ok hC08 (List.forall_mem_nil _) rC0815
theorem pC0816 : scC08.TieOK qC0816 := PB.run_ok hC08 (List.forall_mem_nil _) rC0816
theorem pC0817 : scC08.TieOK qC0817 := PB.run_ok hC08 (List.forall_mem_nil _) rC0817
theorem pC0818 : scC08.TieOK qC0818 := PB.run_ok hC08 (List.forall_mem_nil _) rC0818
theorem pC0819 : scC08.TieOK qC0819 := PB.run_ok hC08 (List.forall_mem_nil _) rC0819
theorem pC0820 : scC08.TieOK qC0820 := PB.run_ok hC08 (List.forall_mem_nil _) rC0820
theorem pC0821 : scC08.TieOK qC0821 := PB.run_ok hC08 (List.forall_mem_nil _) rC0821
theorem pC0822 : scC08.TieOK qC0822 := PB.run_ok hC08 (List.forall_mem_nil _) rC0822
theorem pC0823 : scC08.TieOK qC0823 := PB.run_ok hC08 (List.forall_mem_nil _) rC0823
theorem pC0824 : scC08.TieOK qC0824 := PB.run_ok hC08 (List.forall_mem_nil _) rC0824
theorem pC0825 : scC08.TieOK qC0825 := PB.run_ok hC08 (List.forall_mem_nil _) rC0825
theorem pC0826 : scC08.TieOK qC0826 := PB.run_ok hC08 (List.forall_mem_nil _) rC0826
theorem pC0827 : scC08.TieOK qC0827 := PB.run_ok hC08 (List.forall_mem_nil _) rC0827
theorem pC0828 : scC08.TieOK qC0828 := PB.run_ok hC08 (List.forall_mem_nil _) rC0828
theorem pC0829 : scC08.TieOK qC0829 := PB.run_ok hC08 (List.forall_mem_nil _) rC0829
theorem pC0830 : scC08.TieOK qC0830 := PB.run_ok hC08 (List.forall_mem_nil _) rC0830
theorem pC0831 : scC08.TieOK qC0831 := PB.run_ok hC08 (List.forall_mem_nil _) rC0831
theorem pC0832 : scC08.TieOK qC0832 := PB.run_ok hC08 (List.forall_mem_nil _) rC0832
theorem pC0833 : scC08.TieOK qC0833 := PB.run_ok hC08 (List.forall_mem_nil _) rC0833
theorem pC0834 : scC08.TieOK qC0834 := PB.run_ok hC08 (List.forall_mem_nil _) rC0834
theorem pC0835 : scC08.TieOK qC0835 := PB.run_ok hC08 (List.forall_mem_nil _) rC0835
theorem pC0836 : scC08.TieOK qC0836 := PB.run_ok hC08 (List.forall_mem_nil _) rC0836
theorem pC0837 : scC08.TieOK qC0837 := PB.run_ok hC08 (List.forall_mem_nil _) rC0837
theorem pC0838 : scC08.TieOK qC0838 := PB.run_ok hC08 (List.forall_mem_nil _) rC0838
theorem pC0839 : scC08.TieOK qC0839 := PB.run_ok hC08 (List.forall_mem_nil _) rC0839
theorem pC0840 : scC08.TieOK qC0840 := PB.run_ok hC08 (List.forall_mem_nil _) rC0840
theorem pC0841 : scC08.TieOK qC0841 := PB.run_ok hC08 (List.forall_mem_nil _) rC0841
theorem pC0842 : scC08.TieOK qC0842 := PB.run_ok hC08 (List.forall_mem_nil _) rC0842
theorem pC0843 : scC08.TieOK qC0843 := PB.run_ok hC08 (List.forall_mem_nil _) rC0843
theorem pC0844 : scC08.TieOK qC0844 := PB.run_ok hC08 (List.forall_mem_nil _) rC0844
theorem pC0845 : scC08.TieOK qC0845 := PB.run_ok hC08 (List.forall_mem_nil _) rC0845
theorem pC0846 : scC08.TieOK qC0846 := PB.run_ok hC08 (List.forall_mem_nil _) rC0846
theorem pC0847 : scC08.TieOK qC0847 := PB.run_ok hC08 (List.forall_mem_nil _) rC0847
theorem pC0848 : scC08.TieOK qC0848 := PB.run_ok hC08 (List.forall_mem_nil _) rC0848
theorem pC0849 : scC08.TieOK qC0849 := PB.run_ok hC08 (List.forall_mem_nil _) rC0849
theorem pC0850 : scC08.TieOK qC0850 := PB.run_ok hC08 (List.forall_mem_nil _) rC0850
theorem pC0851 : scC08.TieOK qC0851 := PB.run_ok hC08 (List.forall_mem_nil _) rC0851
theorem pC0852 : scC08.TieOK qC0852 := PB.run_ok hC08 (List.forall_mem_nil _) rC0852
theorem pC0853 : scC08.TieOK qC0853 := PB.run_ok hC08 (List.forall_mem_nil _) rC0853
theorem pC0854 : scC08.TieOK qC0854 := PB.run_ok hC08 (List.forall_mem_nil _) rC0854
theorem pC0855 : scC08.TieOK qC0855 := PB.run_ok hC08 (List.forall_mem_nil _) rC0855
theorem pC0856 : scC08.TieOK qC0856 := PB.run_ok hC08 (List.forall_mem_nil _) rC0856
theorem pC0857 : scC08.TieOK qC0857 := PB.run_ok hC08 (List.forall_mem_nil _) rC0857
theorem pC0858 : scC08.TieOK qC0858 := PB.run_ok hC08 (List.forall_mem_nil _) rC0858
theorem pC0859 : scC08.TieOK qC0859 := PB.run_ok hC08 (List.forall_mem_nil _) rC0859
theorem pC0860 : scC08.TieOK qC0860 := PB.run_ok hC08 (List.forall_mem_nil _) rC0860
theorem pC0861 : scC08.TieOK qC0861 := PB.run_ok hC08 (List.forall_mem_nil _) rC0861
theorem pC0862 : scC08.TieOK qC0862 := PB.run_ok hC08 (List.forall_mem_nil _) rC0862
theorem pC0863 : scC08.TieOK qC0863 := PB.run_ok hC08 (List.forall_mem_nil _) rC0863
theorem pC0864 : scC08.TieOK qC0864 := PB.run_ok hC08 (List.forall_mem_nil _) rC0864
theorem pC0865 : scC08.TieOK qC0865 := PB.run_ok hC08 (List.forall_mem_nil _) rC0865
theorem pC0866 : scC08.TieOK qC0866 := PB.run_ok hC08 (List.forall_mem_nil _) rC0866
theorem pC0867 : scC08.TieOK qC0867 := PB.run_ok hC08 (List.forall_mem_nil _) rC0867
theorem pC0868 : scC08.TieOK qC0868 := PB.run_ok hC08 (List.forall_mem_nil _) rC0868
theorem pC0869 : scC08.TieOK qC0869 := PB.run_ok hC08 (List.forall_mem_nil _) rC0869
theorem pC0870 : scC08.TieOK qC0870 := PB.run_ok hC08 (List.forall_mem_nil _) rC0870
theorem pC0871 : scC08.TieOK qC0871 := PB.run_ok hC08 (List.forall_mem_nil _) rC0871
theorem pC0872 : scC08.TieOK qC0872 := PB.run_ok hC08 (List.forall_mem_nil _) rC0872
theorem pC0873 : scC08.TieOK qC0873 := PB.run_ok hC08 (List.forall_mem_nil _) rC0873
theorem pC0874 : scC08.TieOK qC0874 := PB.run_ok hC08 (List.forall_mem_nil _) rC0874
theorem pC0875 : scC08.TieOK qC0875 := PB.run_ok hC08 (List.forall_mem_nil _) rC0875
theorem pC0876 : scC08.TieOK qC0876 := PB.run_ok hC08 (List.forall_mem_nil _) rC0876
theorem pC0877 : scC08.TieOK qC0877 := PB.run_ok hC08 (List.forall_mem_nil _) rC0877
theorem pC0878 : scC08.TieOK qC0878 := PB.run_ok hC08 (List.forall_mem_nil _) rC0878
theorem kC080 : scC08.Cl nC080 := SB.run_ok hC08 (List.forall_mem_nil _) (List.forall_mem_nil _) cC080
theorem kC081 : scC08.Cl nC081 := SB.run_ok hC08 (List.forall_mem_nil _) (List.forall_mem_nil _) cC081
theorem kC082 : scC08.Cl nC082 := SB.run_ok hC08 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC081, List.forall_mem_cons.2 ⟨pC082, List.forall_mem_nil _⟩⟩) cC082
theorem kC083 : scC08.Cl nC083 := SB.run_ok hC08 (List.forall_mem_cons.2 ⟨kC082, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC083
theorem kC084 : scC08.Cl nC084 := SB.run_ok hC08 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC084, List.forall_mem_cons.2 ⟨pC085, List.forall_mem_nil _⟩⟩) cC084
theorem kC085 : scC08.Cl nC085 := SB.run_ok hC08 (List.forall_mem_cons.2 ⟨kC084, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC086, List.forall_mem_cons.2 ⟨pC0810, List.forall_mem_nil _⟩⟩) cC085
theorem kC086 : scC08.Cl nC086 := SB.run_ok hC08 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0811, List.forall_mem_cons.2 ⟨pC0812, List.forall_mem_cons.2 ⟨pC0813, List.forall_mem_cons.2 ⟨pC0814, List.forall_mem_cons.2 ⟨pC0815, List.forall_mem_cons.2 ⟨pC0816, List.forall_mem_cons.2 ⟨pC0817, List.forall_mem_cons.2 ⟨pC0818, List.forall_mem_cons.2 ⟨pC0819, List.forall_mem_cons.2 ⟨pC0820, List.forall_mem_cons.2 ⟨pC0821, List.forall_mem_cons.2 ⟨pC0822, List.forall_mem_cons.2 ⟨pC0823, List.forall_mem_cons.2 ⟨pC0824, List.forall_mem_cons.2 ⟨pC0825, List.forall_mem_cons.2 ⟨pC0826, List.forall_mem_cons.2 ⟨pC0827, List.forall_mem_cons.2 ⟨pC0828, List.forall_mem_cons.2 ⟨pC0829, List.forall_mem_cons.2 ⟨pC0830, List.forall_mem_cons.2 ⟨pC0831, List.forall_mem_cons.2 ⟨pC0832, List.forall_mem_cons.2 ⟨pC0833, List.forall_mem_cons.2 ⟨pC0834, List.forall_mem_cons.2 ⟨pC0835, List.forall_mem_cons.2 ⟨pC0836, List.forall_mem_cons.2 ⟨pC0837, List.forall_mem_cons.2 ⟨pC0838, List.forall_mem_cons.2 ⟨pC0839, List.forall_mem_cons.2 ⟨pC0840, List.forall_mem_cons.2 ⟨pC0841, List.forall_mem_cons.2 ⟨pC0842, List.forall_mem_cons.2 ⟨pC0843, List.forall_mem_cons.2 ⟨pC0844, List.forall_mem_cons.2 ⟨pC0845, List.forall_mem_cons.2 ⟨pC0846, List.forall_mem_cons.2 ⟨pC0847, List.forall_mem_cons.2 ⟨pC0848, List.forall_mem_cons.2 ⟨pC0849, List.forall_mem_cons.2 ⟨pC0850, List.forall_mem_cons.2 ⟨pC0851, List.forall_mem_cons.2 ⟨pC0852, List.forall_mem_cons.2 ⟨pC0853, List.forall_mem_cons.2 ⟨pC0854, List.forall_mem_cons.2 ⟨pC0855, List.forall_mem_cons.2 ⟨pC0856, List.forall_mem_cons.2 ⟨pC0857, List.forall_mem_cons.2 ⟨pC0858, List.forall_mem_cons.2 ⟨pC0859, List.forall_mem_cons.2 ⟨pC0860, List.forall_mem_cons.2 ⟨pC0861, List.forall_mem_cons.2 ⟨pC0862, List.forall_mem_cons.2 ⟨pC0863, List.forall_mem_cons.2 ⟨pC0864, List.forall_mem_cons.2 ⟨pC0865, List.forall_mem_cons.2 ⟨pC0866, List.forall_mem_cons.2 ⟨pC0867, List.forall_mem_cons.2 ⟨pC0868, List.forall_mem_cons.2 ⟨pC0869, List.forall_mem_cons.2 ⟨pC0870, List.forall_mem_cons.2 ⟨pC0871, List.forall_mem_cons.2 ⟨pC0872, List.forall_mem_cons.2 ⟨pC0873, List.forall_mem_cons.2 ⟨pC0874, List.forall_mem_cons.2 ⟨pC0875, List.forall_mem_cons.2 ⟨pC0876, List.forall_mem_cons.2 ⟨pC0877, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC086
theorem kC087 : scC08.Cl (root true 36) := SB.run_ok hC08 (List.forall_mem_cons.2 ⟨kC080, List.forall_mem_cons.2 ⟨kC081, List.forall_mem_cons.2 ⟨kC083, List.forall_mem_cons.2 ⟨kC085, List.forall_mem_cons.2 ⟨kC086, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC087
theorem kC088 : scC08.Cl nC088 := SB.run_ok hC08 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0878, List.forall_mem_nil _⟩) cC088
theorem kC089 : scC08.Cl (root false 36) := SB.run_ok hC08 (List.forall_mem_cons.2 ⟨kC088, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC089

/-- **Box C08.** -/
theorem boxC08 : BoxOK 417814418554 422212465066 0 :=
  runsC08.box (C := scC08) (x := 422212465066) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC08.top 21198 36 92 = true by decide +kernel) kC087 kC089

end AK
