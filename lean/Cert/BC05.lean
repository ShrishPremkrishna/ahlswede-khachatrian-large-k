import AK.Boxes
import Cert.RC050
import Cert.RC051
import Cert.RC052
import Cert.RC053
import Cert.TC051

/-! # Box C05: biases from 0.3650000 to 0.3700000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC05 : RunsG tabC05 19819 bdC05 brC05 10 where
  half := halfC05
  bd := bdcC05
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC05⟩
  small := smallC05
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC051⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC052⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC053⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC054⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC055⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC056⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC057⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC058⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC059⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC0510⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC0511⟩
    exact ⟨110, 7, by omega, by omega, rowsC0512⟩
  len := lenC05
  cant := cantC05
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC05⟩
  fits := fitsC05
  pos := posC05

theorem hC05 : nth scC05.h 0 = 0 := by decide +kernel

theorem pC050 : scC05.TieOK qC050 := PB.run_ok hC05 (List.forall_mem_nil _) rC050
theorem pC051 : scC05.TieOK qC051 := PB.run_ok hC05 (List.forall_mem_nil _) rC051
theorem pC052 : scC05.TieOK qC052 := PB.run_ok hC05 (List.forall_mem_nil _) rC052
theorem pC053 : scC05.TieOK qC053 := PB.run_ok hC05 (List.forall_mem_nil _) rC053
theorem pC054 : scC05.TieOK qC054 := PB.run_ok hC05 (List.forall_mem_nil _) rC054
theorem pC055 : scC05.TieOK qC055 := PB.run_ok hC05 (List.forall_mem_nil _) rC055
theorem pC056 : scC05.TieOK qC056 := PB.run_ok hC05 (List.forall_mem_nil _) rC056
theorem pC057 : scC05.TieOK qC057 := PB.run_ok hC05 (List.forall_mem_nil _) rC057
theorem pC058 : scC05.TieOK qC058 := PB.run_ok hC05 (List.forall_mem_nil _) rC058
theorem pC059 : scC05.TieOK qC059 := PB.run_ok hC05 (List.forall_mem_nil _) rC059
theorem pC0510 : scC05.TieOK qC0510 := PB.run_ok hC05 (List.forall_mem_nil _) rC0510
theorem pC0511 : scC05.TieOK qC0511 := PB.run_ok hC05 (List.forall_mem_nil _) rC0511
theorem pC0512 : scC05.TieOK qC0512 := PB.run_ok hC05 (List.forall_mem_nil _) rC0512
theorem pC0513 : scC05.TieOK qC0513 := PB.run_ok hC05 (List.forall_mem_nil _) rC0513
theorem pC0514 : scC05.TieOK qC0514 := PB.run_ok hC05 (List.forall_mem_nil _) rC0514
theorem pC0515 : scC05.TieOK qC0515 := PB.run_ok hC05 (List.forall_mem_nil _) rC0515
theorem pC0516 : scC05.TieOK qC0516 := PB.run_ok hC05 (List.forall_mem_nil _) rC0516
theorem pC0517 : scC05.TieOK qC0517 := PB.run_ok hC05 (List.forall_mem_nil _) rC0517
theorem kC050 : scC05.Cl nC050 := SB.run_ok hC05 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC050, List.forall_mem_cons.2 ⟨pC051, List.forall_mem_cons.2 ⟨pC052, List.forall_mem_cons.2 ⟨pC053, List.forall_mem_cons.2 ⟨pC054, List.forall_mem_cons.2 ⟨pC055, List.forall_mem_cons.2 ⟨pC056, List.forall_mem_cons.2 ⟨pC057, List.forall_mem_cons.2 ⟨pC058, List.forall_mem_cons.2 ⟨pC059, List.forall_mem_cons.2 ⟨pC0510, List.forall_mem_cons.2 ⟨pC0511, List.forall_mem_cons.2 ⟨pC0512, List.forall_mem_cons.2 ⟨pC0513, List.forall_mem_cons.2 ⟨pC0514, List.forall_mem_cons.2 ⟨pC0515, List.forall_mem_cons.2 ⟨pC0516, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC050
theorem kC051 : scC05.Cl (root true 36) := SB.run_ok hC05 (List.forall_mem_cons.2 ⟨kC050, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC051
theorem kC052 : scC05.Cl (root false 36) := SB.run_ok hC05 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0517, List.forall_mem_nil _⟩) cC052

/-- **Box C05.** -/
theorem boxC05 : BoxOK 401321744138 406819302278 0 :=
  runsC05.box (C := scC05) (x := 406819302278) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC05.top 19819 36 92 = true by decide +kernel) kC051 kC052

end AK
