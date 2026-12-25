import AK.Boxes
import Cert.RC300
import Cert.RC301
import Cert.RC302
import Cert.TC301

/-! # Box C30: biases from 0.4800000 to 0.5000000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC30 : RunsG tabC30 16384 bdC30 brC30 10 where
  half := halfC30
  bd := bdcC30
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC30⟩
  small := smallC30
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC301⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC302⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC303⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC304⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC305⟩
    exact ⟨50, 9, by omega, by omega, rowsC306⟩
  len := lenC30
  cant := cantC30
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC30⟩
  fits := fitsC30
  pos := posC30

theorem hC30 : nth scC30.h 0 = 0 := by decide +kernel

theorem kC300 : scC30.Cl (root true 36) := SB.run_ok hC30 (List.forall_mem_nil _) (List.forall_mem_nil _) cC300
theorem kC301 : scC30.Cl (root false 36) := SB.run_ok hC30 (List.forall_mem_nil _) (List.forall_mem_nil _) cC301

/-- **Box C30.** -/
theorem boxC30 : BoxOK 527765581332 549755813888 2 :=
  runsC30.box (C := scC30) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC30.top 16384 36 46 = true by decide +kernel) kC300 kC301

end AK
