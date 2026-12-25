import AK.Boxes
import Cert.RC020
import Cert.RC021
import Cert.RC022
import Cert.TC021

/-! # Box C02: biases from 0.3450000 to 0.3550000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC02 : RunsG tabC02 18018 bdC02 brC02 10 where
  half := halfC02
  bd := bdcC02
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC02⟩
  small := smallC02
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC021⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC022⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC023⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC024⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC025⟩
    exact ⟨50, 9, by omega, by omega, rowsC026⟩
  len := lenC02
  cant := cantC02
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC02⟩
  fits := fitsC02
  pos := posC02

theorem hC02 : nth scC02.h 0 = 0 := by decide +kernel

theorem pC020 : scC02.TieOK qC020 := PB.run_ok hC02 (List.forall_mem_nil _) rC020
theorem pC021 : scC02.TieOK qC021 := PB.run_ok hC02 (List.forall_mem_nil _) rC021
theorem pC022 : scC02.TieOK qC022 := PB.run_ok hC02 (List.forall_mem_nil _) rC022
theorem pC023 : scC02.TieOK qC023 := PB.run_ok hC02 (List.forall_mem_nil _) rC023
theorem pC024 : scC02.TieOK qC024 := PB.run_ok hC02 (List.forall_mem_nil _) rC024
theorem kC020 : scC02.Cl nC020 := SB.run_ok hC02 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC020, List.forall_mem_nil _⟩) cC020
theorem kC021 : scC02.Cl (root true 36) := SB.run_ok hC02 (List.forall_mem_cons.2 ⟨kC020, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC021, List.forall_mem_cons.2 ⟨pC022, List.forall_mem_cons.2 ⟨pC023, List.forall_mem_nil _⟩⟩⟩) cC021
theorem kC022 : scC02.Cl (root false 36) := SB.run_ok hC02 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC024, List.forall_mem_nil _⟩) cC022

/-- **Box C02.** -/
theorem boxC02 : BoxOK 379331511582 390326627861 0 :=
  runsC02.box (C := scC02) (x := 390326627861) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC02.top 18018 36 46 = true by decide +kernel) kC021 kC022

end AK
