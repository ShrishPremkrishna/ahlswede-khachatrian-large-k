import AK.Boxes
import Cert.RC030
import Cert.RC031
import Cert.RC032
import Cert.TC031

/-! # Box C03: biases from 0.3550000 to 0.3600000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC03 : RunsG tabC03 18913 bdC03 brC03 10 where
  half := halfC03
  bd := bdcC03
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC03⟩
  small := smallC03
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC031⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC032⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC033⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC034⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC035⟩
    exact ⟨50, 9, by omega, by omega, rowsC036⟩
  len := lenC03
  cant := cantC03
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC03⟩
  fits := fitsC03
  pos := posC03

theorem hC03 : nth scC03.h 0 = 0 := by decide +kernel

theorem pC030 : scC03.TieOK qC030 := PB.run_ok hC03 (List.forall_mem_nil _) rC030
theorem pC031 : scC03.TieOK qC031 := PB.run_ok hC03 (List.forall_mem_nil _) rC031
theorem pC032 : scC03.TieOK qC032 := PB.run_ok hC03 (List.forall_mem_nil _) rC032
theorem pC033 : scC03.TieOK qC033 := PB.run_ok hC03 (List.forall_mem_nil _) rC033
theorem pC034 : scC03.TieOK qC034 := PB.run_ok hC03 (List.forall_mem_nil _) rC034
theorem pC035 : scC03.TieOK qC035 := PB.run_ok hC03 (List.forall_mem_nil _) rC035
theorem pC036 : scC03.TieOK qC036 := PB.run_ok hC03 (List.forall_mem_nil _) rC036
theorem kC030 : scC03.Cl (root true 36) := SB.run_ok hC03 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC030, List.forall_mem_cons.2 ⟨pC031, List.forall_mem_cons.2 ⟨pC032, List.forall_mem_cons.2 ⟨pC033, List.forall_mem_cons.2 ⟨pC034, List.forall_mem_cons.2 ⟨pC035, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC030
theorem kC031 : scC03.Cl (root false 36) := SB.run_ok hC03 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC036, List.forall_mem_nil _⟩) cC031

/-- **Box C03.** -/
theorem boxC03 : BoxOK 390326627860 395824186000 0 :=
  runsC03.box (C := scC03) (x := 395824186000) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC03.top 18913 36 46 = true by decide +kernel) kC030 kC031

end AK
