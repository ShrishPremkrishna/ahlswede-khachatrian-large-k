import AK.Boxes
import Cert.RC010
import Cert.RC011
import Cert.RC012
import Cert.TC011

/-! # Box C01: biases from 0.3333333 to 0.3450000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC01 : RunsG tabC01 16990 bdC01 brC01 10 where
  half := halfC01
  bd := bdcC01
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC01⟩
  small := smallC01
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC011⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC012⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC013⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC014⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC015⟩
    exact ⟨50, 9, by omega, by omega, rowsC016⟩
  len := lenC01
  cant := cantC01
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC01⟩
  fits := fitsC01
  pos := posC01

theorem hC01 : nth scC01.h 0 = 0 := by decide +kernel

theorem pC010 : scC01.TieOK qC010 := PB.run_ok hC01 (List.forall_mem_nil _) rC010
theorem kC010 : scC01.Cl (root true 36) := SB.run_ok hC01 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC010, List.forall_mem_nil _⟩) cC010
theorem kC011 : scC01.Cl (root false 36) := SB.run_ok hC01 (List.forall_mem_nil _) (List.forall_mem_nil _) cC011

/-- **Box C01.** -/
theorem boxC01 : BoxOK 366503875888 379331511583 0 :=
  runsC01.box (C := scC01) (x := 379331511583) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC01.top 16990 36 46 = true by decide +kernel) kC010 kC011

end AK
