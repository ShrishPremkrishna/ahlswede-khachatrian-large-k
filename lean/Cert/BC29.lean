import AK.Boxes
import Cert.RC290
import Cert.RC291
import Cert.RC292
import Cert.TC291

/-! # Box C29: biases from 0.4700000 to 0.4800000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC29 : RunsG tabC29 17720 bdC29 brC29 10 where
  half := halfC29
  bd := bdcC29
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC29⟩
  small := smallC29
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC291⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC292⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC293⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC294⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC295⟩
    exact ⟨50, 9, by omega, by omega, rowsC296⟩
  len := lenC29
  cant := cantC29
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC29⟩
  fits := fitsC29
  pos := posC29

theorem hC29 : nth scC29.h 0 = 0 := by decide +kernel

theorem kC290 : scC29.Cl (root true 36) := SB.run_ok hC29 (List.forall_mem_nil _) (List.forall_mem_nil _) cC290
theorem kC291 : scC29.Cl (root false 36) := SB.run_ok hC29 (List.forall_mem_nil _) (List.forall_mem_nil _) cC291

/-- **Box C29.** -/
theorem boxC29 : BoxOK 516770465054 527765581333 2 :=
  runsC29.box (C := scC29) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC29.top 17720 36 46 = true by decide +kernel) kC290 kC291

end AK
