import AK.Boxes
import Cert.RC040
import Cert.RC041
import Cert.RC042
import Cert.TC041

/-! # Box C04: biases from 0.3600000 to 0.3650000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC04 : RunsG tabC04 19365 bdC04 brC04 10 where
  half := halfC04
  bd := bdcC04
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC04⟩
  small := smallC04
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC041⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC042⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC043⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC044⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC045⟩
    exact ⟨50, 9, by omega, by omega, rowsC046⟩
  len := lenC04
  cant := cantC04
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC04⟩
  fits := fitsC04
  pos := posC04

theorem hC04 : nth scC04.h 0 = 0 := by decide +kernel

theorem pC040 : scC04.TieOK qC040 := PB.run_ok hC04 (List.forall_mem_nil _) rC040
theorem pC041 : scC04.TieOK qC041 := PB.run_ok hC04 (List.forall_mem_nil _) rC041
theorem pC042 : scC04.TieOK qC042 := PB.run_ok hC04 (List.forall_mem_nil _) rC042
theorem pC043 : scC04.TieOK qC043 := PB.run_ok hC04 (List.forall_mem_nil _) rC043
theorem pC044 : scC04.TieOK qC044 := PB.run_ok hC04 (List.forall_mem_nil _) rC044
theorem pC045 : scC04.TieOK qC045 := PB.run_ok hC04 (List.forall_mem_cons.2 ⟨pC044, List.forall_mem_nil _⟩) rC045
theorem pC046 : scC04.TieOK qC046 := PB.run_ok hC04 (List.forall_mem_nil _) rC046
theorem pC047 : scC04.TieOK qC047 := PB.run_ok hC04 (List.forall_mem_nil _) rC047
theorem pC048 : scC04.TieOK qC048 := PB.run_ok hC04 (List.forall_mem_nil _) rC048
theorem pC049 : scC04.TieOK qC049 := PB.run_ok hC04 (List.forall_mem_cons.2 ⟨pC048, List.forall_mem_nil _⟩) rC049
theorem pC0410 : scC04.TieOK qC0410 := PB.run_ok hC04 (List.forall_mem_nil _) rC0410
theorem kC040 : scC04.Cl nC040 := SB.run_ok hC04 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC040, List.forall_mem_nil _⟩) cC040
theorem kC041 : scC04.Cl nC041 := SB.run_ok hC04 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC045, List.forall_mem_nil _⟩) cC041
theorem kC042 : scC04.Cl (root true 36) := SB.run_ok hC04 (List.forall_mem_cons.2 ⟨kC040, List.forall_mem_cons.2 ⟨kC041, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC041, List.forall_mem_cons.2 ⟨pC042, List.forall_mem_cons.2 ⟨pC043, List.forall_mem_nil _⟩⟩⟩) cC042
theorem kC043 : scC04.Cl nC043 := SB.run_ok hC04 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC046, List.forall_mem_cons.2 ⟨pC047, List.forall_mem_cons.2 ⟨pC049, List.forall_mem_cons.2 ⟨pC0410, List.forall_mem_nil _⟩⟩⟩⟩) cC043
theorem kC044 : scC04.Cl (root false 36) := SB.run_ok hC04 (List.forall_mem_cons.2 ⟨kC043, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC044

/-- **Box C04.** -/
theorem boxC04 : BoxOK 395824185999 401321744139 0 :=
  runsC04.box (C := scC04) (x := 401321744139) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC04.top 19365 36 46 = true by decide +kernel) kC042 kC044

end AK
