import KSums.Boxes
import AK.RunC000
import AK.RunC001
import AK.RunC002
import AK.RunC003
import AK.RunC004
import AK.RunC005
import AK.RunC006
import AK.TreeC00
import AK.RunS000
import AK.RunS001
import AK.RunS002
import AK.RunS003
import AK.TreeS00

/-! # The tables of the boxes S00 and C00, written by `kernel/mklow.py` -/

namespace KSums

theorem runsC00 : Runs tabC00 bdC00 brC00 10 where
  half := halfC00
  bd := bdcheckC00
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrC00⟩
  small := smallC00
  rows := fun k hk => by
    have hk : k < 117 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsC001⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsC002⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨40, 20, by omega, by omega, rowsC003⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨60, 20, by omega, by omega, rowsC004⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨80, 20, by omega, by omega, rowsC005⟩
    exact ⟨100, 17, by omega, by omega, rowsC006⟩
  len := lenC00
  cant := cantC00
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC00⟩
  fits := fitsC00
  pos := posC00

theorem runsS00 : Runs tabS00 bdS00 brS00 10 where
  half := halfS00
  bd := bdcheckS00
  sine := ⟨Or.inl ⟨rfl, rfl⟩, sinerrS00⟩
  small := smallS00
  rows := fun k hk => by
    have hk : k < 59 := hk
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨0, 20, by omega, by omega, rowsS001⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨20, 20, by omega, by omega, rowsS002⟩
    exact ⟨40, 19, by omega, by omega, rowsS003⟩
  len := lenS00
  cant := cantS00
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsS00⟩
  fits := fitsS00
  pos := posS00

end KSums
