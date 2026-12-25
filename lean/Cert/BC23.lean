import AK.Boxes
import Cert.RC230
import Cert.RC231
import Cert.RC232
import Cert.RC233
import Cert.TC231

/-! # Box C23: biases from 0.4250000 to 0.4300000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC23 : RunsG tabC23 21292 bdC23 brC23 10 where
  half := halfC23
  bd := bdcC23
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC23⟩
  small := smallC23
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC231⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC232⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC233⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC234⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC235⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC236⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC237⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC238⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC239⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2310⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2311⟩
    exact ⟨110, 7, by omega, by omega, rowsC2312⟩
  len := lenC23
  cant := cantC23
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC23⟩
  fits := fitsC23
  pos := posC23

theorem hC23 : nth scC23.h 0 = 0 := by decide +kernel

theorem pC230 : scC23.TieOK qC230 := PB.run_ok hC23 (List.forall_mem_nil _) rC230
theorem pC231 : scC23.TieOK qC231 := PB.run_ok hC23 (List.forall_mem_nil _) rC231
theorem pC232 : scC23.TieOK qC232 := PB.run_ok hC23 (List.forall_mem_nil _) rC232
theorem pC233 : scC23.TieOK qC233 := PB.run_ok hC23 (List.forall_mem_nil _) rC233
theorem pC234 : scC23.TieOK qC234 := PB.run_ok hC23 (List.forall_mem_nil _) rC234
theorem pC235 : scC23.TieOK qC235 := PB.run_ok hC23 (List.forall_mem_nil _) rC235
theorem pC236 : scC23.TieOK qC236 := PB.run_ok hC23 (List.forall_mem_nil _) rC236
theorem pC237 : scC23.TieOK qC237 := PB.run_ok hC23 (List.forall_mem_nil _) rC237
theorem pC238 : scC23.TieOK qC238 := PB.run_ok hC23 (List.forall_mem_nil _) rC238
theorem pC239 : scC23.TieOK qC239 := PB.run_ok hC23 (List.forall_mem_nil _) rC239
theorem pC2310 : scC23.TieOK qC2310 := PB.run_ok hC23 (List.forall_mem_nil _) rC2310
theorem pC2311 : scC23.TieOK qC2311 := PB.run_ok hC23 (List.forall_mem_cons.2 ⟨pC2310, List.forall_mem_nil _⟩) rC2311
theorem pC2312 : scC23.TieOK qC2312 := PB.run_ok hC23 (List.forall_mem_nil _) rC2312
theorem kC230 : scC23.Cl nC230 := SB.run_ok hC23 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC230, List.forall_mem_cons.2 ⟨pC231, List.forall_mem_nil _⟩⟩) cC230
theorem kC231 : scC23.Cl nC231 := SB.run_ok hC23 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC233, List.forall_mem_cons.2 ⟨pC234, List.forall_mem_cons.2 ⟨pC235, List.forall_mem_cons.2 ⟨pC236, List.forall_mem_cons.2 ⟨pC237, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC231
theorem kC232 : scC23.Cl (root true 36) := SB.run_ok hC23 (List.forall_mem_cons.2 ⟨kC230, List.forall_mem_cons.2 ⟨kC231, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC232, List.forall_mem_nil _⟩) cC232
theorem kC233 : scC23.Cl nC233 := SB.run_ok hC23 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2311, List.forall_mem_cons.2 ⟨pC2312, List.forall_mem_nil _⟩⟩) cC233
theorem kC234 : scC23.Cl (root false 36) := SB.run_ok hC23 (List.forall_mem_cons.2 ⟨kC233, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC238, List.forall_mem_cons.2 ⟨pC239, List.forall_mem_nil _⟩⟩) cC234

/-- **Box C23.** -/
theorem boxC23 : BoxOK 467292441804 472789999944 2 :=
  runsC23.box (C := scC23) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC23.top 21292 36 92 = true by decide +kernel) kC232 kC234

end AK
