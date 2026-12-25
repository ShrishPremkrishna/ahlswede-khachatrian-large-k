import AK.Boxes
import Cert.RC270
import Cert.RC271
import Cert.RC272
import Cert.TC271

/-! # Box C27: biases from 0.4500000 to 0.4600000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC27 : RunsG tabC27 19110 bdC27 brC27 10 where
  half := halfC27
  bd := bdcC27
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC27⟩
  small := smallC27
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC271⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC272⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC273⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC274⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC275⟩
    exact ⟨50, 9, by omega, by omega, rowsC276⟩
  len := lenC27
  cant := cantC27
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC27⟩
  fits := fitsC27
  pos := posC27

theorem hC27 : nth scC27.h 0 = 0 := by decide +kernel

theorem pC270 : scC27.TieOK qC270 := PB.run_ok hC27 (List.forall_mem_nil _) rC270
theorem pC271 : scC27.TieOK qC271 := PB.run_ok hC27 (List.forall_mem_nil _) rC271
theorem pC272 : scC27.TieOK qC272 := PB.run_ok hC27 (List.forall_mem_nil _) rC272
theorem pC273 : scC27.TieOK qC273 := PB.run_ok hC27 (List.forall_mem_nil _) rC273
theorem pC274 : scC27.TieOK qC274 := PB.run_ok hC27 (List.forall_mem_nil _) rC274
theorem pC275 : scC27.TieOK qC275 := PB.run_ok hC27 (List.forall_mem_nil _) rC275
theorem pC276 : scC27.TieOK qC276 := PB.run_ok hC27 (List.forall_mem_nil _) rC276
theorem kC270 : scC27.Cl (root true 36) := SB.run_ok hC27 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC270, List.forall_mem_cons.2 ⟨pC271, List.forall_mem_cons.2 ⟨pC272, List.forall_mem_cons.2 ⟨pC273, List.forall_mem_nil _⟩⟩⟩⟩) cC270
theorem kC271 : scC27.Cl (root false 36) := SB.run_ok hC27 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC274, List.forall_mem_cons.2 ⟨pC275, List.forall_mem_cons.2 ⟨pC276, List.forall_mem_nil _⟩⟩⟩) cC271

/-- **Box C27.** -/
theorem boxC27 : BoxOK 494780232499 505775348777 2 :=
  runsC27.box (C := scC27) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC27.top 19110 36 46 = true by decide +kernel) kC270 kC271

end AK
