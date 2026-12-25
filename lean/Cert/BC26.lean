import AK.Boxes
import Cert.RC260
import Cert.RC261
import Cert.RC262
import Cert.RC263
import Cert.TC261

/-! # Box C26: biases from 0.4400000 to 0.4500000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC26 : RunsG tabC26 19824 bdC26 brC26 10 where
  half := halfC26
  bd := bdcC26
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC26⟩
  small := smallC26
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC261⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC262⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC263⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC264⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC265⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC266⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC267⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC268⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC269⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2610⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2611⟩
    exact ⟨110, 7, by omega, by omega, rowsC2612⟩
  len := lenC26
  cant := cantC26
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC26⟩
  fits := fitsC26
  pos := posC26

theorem hC26 : nth scC26.h 0 = 0 := by decide +kernel

theorem pC260 : scC26.TieOK qC260 := PB.run_ok hC26 (List.forall_mem_nil _) rC260
theorem pC261 : scC26.TieOK qC261 := PB.run_ok hC26 (List.forall_mem_nil _) rC261
theorem pC262 : scC26.TieOK qC262 := PB.run_ok hC26 (List.forall_mem_nil _) rC262
theorem pC263 : scC26.TieOK qC263 := PB.run_ok hC26 (List.forall_mem_nil _) rC263
theorem pC264 : scC26.TieOK qC264 := PB.run_ok hC26 (List.forall_mem_nil _) rC264
theorem kC260 : scC26.Cl nC260 := SB.run_ok hC26 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC260, List.forall_mem_cons.2 ⟨pC261, List.forall_mem_cons.2 ⟨pC262, List.forall_mem_cons.2 ⟨pC263, List.forall_mem_nil _⟩⟩⟩⟩) cC260
theorem kC261 : scC26.Cl (root true 36) := SB.run_ok hC26 (List.forall_mem_cons.2 ⟨kC260, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC261
theorem kC262 : scC26.Cl (root false 36) := SB.run_ok hC26 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC264, List.forall_mem_nil _⟩) cC262

/-- **Box C26.** -/
theorem boxC26 : BoxOK 483785116221 494780232500 2 :=
  runsC26.box (C := scC26) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC26.top 19824 36 92 = true by decide +kernel) kC261 kC262

end AK
