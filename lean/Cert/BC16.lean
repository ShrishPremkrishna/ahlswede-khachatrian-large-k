import AK.Boxes
import Cert.RC160
import Cert.RC161
import Cert.RC162
import Cert.RC163
import Cert.TC161

/-! # Box C16: biases from 0.4000000 to 0.4050000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC16 : RunsG tabC16 20803 bdC16 brC16 10 where
  half := halfC16
  bd := bdcC16
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC16⟩
  small := smallC16
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC161⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC162⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC163⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC164⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC165⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC166⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC167⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC168⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC169⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1610⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1611⟩
    exact ⟨110, 7, by omega, by omega, rowsC1612⟩
  len := lenC16
  cant := cantC16
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC16⟩
  fits := fitsC16
  pos := posC16

theorem hC16 : nth scC16.h 0 = 0 := by decide +kernel

theorem pC160 : scC16.TieOK qC160 := PB.run_ok hC16 (List.forall_mem_nil _) rC160
theorem pC161 : scC16.TieOK qC161 := PB.run_ok hC16 (List.forall_mem_nil _) rC161
theorem pC162 : scC16.TieOK qC162 := PB.run_ok hC16 (List.forall_mem_nil _) rC162
theorem pC163 : scC16.TieOK qC163 := PB.run_ok hC16 (List.forall_mem_nil _) rC163
theorem pC164 : scC16.TieOK qC164 := PB.run_ok hC16 (List.forall_mem_nil _) rC164
theorem pC165 : scC16.TieOK qC165 := PB.run_ok hC16 (List.forall_mem_nil _) rC165
theorem pC166 : scC16.TieOK qC166 := PB.run_ok hC16 (List.forall_mem_nil _) rC166
theorem pC167 : scC16.TieOK qC167 := PB.run_ok hC16 (List.forall_mem_nil _) rC167
theorem pC168 : scC16.TieOK qC168 := PB.run_ok hC16 (List.forall_mem_nil _) rC168
theorem pC169 : scC16.TieOK qC169 := PB.run_ok hC16 (List.forall_mem_nil _) rC169
theorem kC160 : scC16.Cl nC160 := SB.run_ok hC16 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC160, List.forall_mem_cons.2 ⟨pC161, List.forall_mem_cons.2 ⟨pC162, List.forall_mem_cons.2 ⟨pC163, List.forall_mem_cons.2 ⟨pC164, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC160
theorem kC161 : scC16.Cl (root true 36) := SB.run_ok hC16 (List.forall_mem_cons.2 ⟨kC160, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC161
theorem kC162 : scC16.Cl nC162 := SB.run_ok hC16 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC165, List.forall_mem_cons.2 ⟨pC166, List.forall_mem_cons.2 ⟨pC167, List.forall_mem_cons.2 ⟨pC168, List.forall_mem_cons.2 ⟨pC169, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC162
theorem kC163 : scC16.Cl (root false 36) := SB.run_ok hC16 (List.forall_mem_cons.2 ⟨kC162, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC163

/-- **Box C16.** -/
theorem boxC16 : BoxOK 439804651110 445302209250 2 :=
  runsC16.box (C := scC16) (x := 445302209250) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC16.top 20803 36 92 = true by decide +kernel) kC161 kC163

end AK
