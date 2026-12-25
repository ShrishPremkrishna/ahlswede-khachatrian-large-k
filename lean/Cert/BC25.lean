import AK.Boxes
import Cert.RC250
import Cert.RC251
import Cert.RC252
import Cert.RC253
import Cert.TC251

/-! # Box C25: biases from 0.4350000 to 0.4400000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC25 : RunsG tabC25 20552 bdC25 brC25 10 where
  half := halfC25
  bd := bdcC25
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC25⟩
  small := smallC25
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC251⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC252⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC253⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC254⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC255⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC256⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC257⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC258⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC259⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2510⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2511⟩
    exact ⟨110, 7, by omega, by omega, rowsC2512⟩
  len := lenC25
  cant := cantC25
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC25⟩
  fits := fitsC25
  pos := posC25

theorem hC25 : nth scC25.h 0 = 0 := by decide +kernel

theorem pC250 : scC25.TieOK qC250 := PB.run_ok hC25 (List.forall_mem_nil _) rC250
theorem pC251 : scC25.TieOK qC251 := PB.run_ok hC25 (List.forall_mem_nil _) rC251
theorem pC252 : scC25.TieOK qC252 := PB.run_ok hC25 (List.forall_mem_nil _) rC252
theorem pC253 : scC25.TieOK qC253 := PB.run_ok hC25 (List.forall_mem_nil _) rC253
theorem pC254 : scC25.TieOK qC254 := PB.run_ok hC25 (List.forall_mem_nil _) rC254
theorem kC250 : scC25.Cl (root true 36) := SB.run_ok hC25 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC250, List.forall_mem_cons.2 ⟨pC251, List.forall_mem_cons.2 ⟨pC252, List.forall_mem_cons.2 ⟨pC253, List.forall_mem_nil _⟩⟩⟩⟩) cC250
theorem kC251 : scC25.Cl (root false 36) := SB.run_ok hC25 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC254, List.forall_mem_nil _⟩) cC251

/-- **Box C25.** -/
theorem boxC25 : BoxOK 478287558082 483785116222 2 :=
  runsC25.box (C := scC25) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC25.top 20552 36 92 = true by decide +kernel) kC250 kC251

end AK
