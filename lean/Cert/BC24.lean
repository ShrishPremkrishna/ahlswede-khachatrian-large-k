import AK.Boxes
import Cert.RC240
import Cert.RC241
import Cert.RC242
import Cert.RC243
import Cert.TC241

/-! # Box C24: biases from 0.4300000 to 0.4350000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC24 : RunsG tabC24 20920 bdC24 brC24 10 where
  half := halfC24
  bd := bdcC24
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC24⟩
  small := smallC24
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC241⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC242⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC243⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC244⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC245⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC246⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC247⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC248⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC249⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2410⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2411⟩
    exact ⟨110, 7, by omega, by omega, rowsC2412⟩
  len := lenC24
  cant := cantC24
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC24⟩
  fits := fitsC24
  pos := posC24

theorem hC24 : nth scC24.h 0 = 0 := by decide +kernel

theorem pC240 : scC24.TieOK qC240 := PB.run_ok hC24 (List.forall_mem_nil _) rC240
theorem pC241 : scC24.TieOK qC241 := PB.run_ok hC24 (List.forall_mem_nil _) rC241
theorem pC242 : scC24.TieOK qC242 := PB.run_ok hC24 (List.forall_mem_nil _) rC242
theorem pC243 : scC24.TieOK qC243 := PB.run_ok hC24 (List.forall_mem_nil _) rC243
theorem pC244 : scC24.TieOK qC244 := PB.run_ok hC24 (List.forall_mem_nil _) rC244
theorem pC245 : scC24.TieOK qC245 := PB.run_ok hC24 (List.forall_mem_nil _) rC245
theorem pC246 : scC24.TieOK qC246 := PB.run_ok hC24 (List.forall_mem_nil _) rC246
theorem kC240 : scC24.Cl nC240 := SB.run_ok hC24 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC240, List.forall_mem_nil _⟩) cC240
theorem kC241 : scC24.Cl nC241 := SB.run_ok hC24 (List.forall_mem_cons.2 ⟨kC240, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC241, List.forall_mem_cons.2 ⟨pC242, List.forall_mem_cons.2 ⟨pC243, List.forall_mem_nil _⟩⟩⟩) cC241
theorem kC242 : scC24.Cl (root true 36) := SB.run_ok hC24 (List.forall_mem_cons.2 ⟨kC241, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC242
theorem kC243 : scC24.Cl nC243 := SB.run_ok hC24 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC244, List.forall_mem_cons.2 ⟨pC245, List.forall_mem_cons.2 ⟨pC246, List.forall_mem_nil _⟩⟩⟩) cC243
theorem kC244 : scC24.Cl (root false 36) := SB.run_ok hC24 (List.forall_mem_cons.2 ⟨kC243, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC244

/-- **Box C24.** -/
theorem boxC24 : BoxOK 472789999943 478287558083 2 :=
  runsC24.box (C := scC24) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC24.top 20920 36 92 = true by decide +kernel) kC242 kC244

end AK
