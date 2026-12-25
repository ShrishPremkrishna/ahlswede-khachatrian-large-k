import AK.Boxes
import Cert.RC280
import Cert.RC281
import Cert.RC282
import Cert.TC281

/-! # Box C28: biases from 0.4600000 to 0.4700000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC28 : RunsG tabC28 18409 bdC28 brC28 10 where
  half := halfC28
  bd := bdcC28
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC28⟩
  small := smallC28
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC281⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC282⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC283⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC284⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC285⟩
    exact ⟨50, 9, by omega, by omega, rowsC286⟩
  len := lenC28
  cant := cantC28
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC28⟩
  fits := fitsC28
  pos := posC28

theorem hC28 : nth scC28.h 0 = 0 := by decide +kernel

theorem kC280 : scC28.Cl (root true 36) := SB.run_ok hC28 (List.forall_mem_nil _) (List.forall_mem_nil _) cC280
theorem kC281 : scC28.Cl (root false 36) := SB.run_ok hC28 (List.forall_mem_nil _) (List.forall_mem_nil _) cC281

/-- **Box C28.** -/
theorem boxC28 : BoxOK 505775348776 516770465055 2 :=
  runsC28.box (C := scC28) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC28.top 18409 36 46 = true by decide +kernel) kC280 kC281

end AK
