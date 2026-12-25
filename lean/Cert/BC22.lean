import AK.Boxes
import Cert.RC220
import Cert.RC221
import Cert.RC222
import Cert.RC223
import Cert.RC224
import Cert.RC225
import Cert.TC221
import Cert.TC222

/-! # Box C22: biases from 0.4200000 to 0.4250000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC22 : RunsG tabC22 21667 bdC22 brC22 10 where
  half := halfC22
  bd := bdcC22
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC22⟩
  small := smallC22
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC221⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC222⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC223⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC224⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC225⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC226⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC227⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC228⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC229⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2210⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2211⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC2212⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC2213⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC2214⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC2215⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC2216⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC2217⟩
    exact ⟨170, 4, by omega, by omega, rowsC2218⟩
  len := lenC22
  cant := cantC22
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC22⟩
  fits := fitsC22
  pos := posC22

theorem hC22 : nth scC22.h 0 = 0 := by decide +kernel

theorem pC220 : scC22.TieOK qC220 := PB.run_ok hC22 (List.forall_mem_nil _) rC220
theorem pC221 : scC22.TieOK qC221 := PB.run_ok hC22 (List.forall_mem_nil _) rC221
theorem pC222 : scC22.TieOK qC222 := PB.run_ok hC22 (List.forall_mem_nil _) rC222
theorem pC223 : scC22.TieOK qC223 := PB.run_ok hC22 (List.forall_mem_nil _) rC223
theorem pC224 : scC22.TieOK qC224 := PB.run_ok hC22 (List.forall_mem_nil _) rC224
theorem pC225 : scC22.TieOK qC225 := PB.run_ok hC22 (List.forall_mem_nil _) rC225
theorem pC226 : scC22.TieOK qC226 := PB.run_ok hC22 (List.forall_mem_nil _) rC226
theorem pC227 : scC22.TieOK qC227 := PB.run_ok hC22 (List.forall_mem_nil _) rC227
theorem pC228 : scC22.TieOK qC228 := PB.run_ok hC22 (List.forall_mem_nil _) rC228
theorem pC229 : scC22.TieOK qC229 := PB.run_ok hC22 (List.forall_mem_nil _) rC229
theorem pC2210 : scC22.TieOK qC2210 := PB.run_ok hC22 (List.forall_mem_nil _) rC2210
theorem pC2211 : scC22.TieOK qC2211 := PB.run_ok hC22 (List.forall_mem_nil _) rC2211
theorem pC2212 : scC22.TieOK qC2212 := PB.run_ok hC22 (List.forall_mem_nil _) rC2212
theorem pC2213 : scC22.TieOK qC2213 := PB.run_ok hC22 (List.forall_mem_cons.2 ⟨pC2212, List.forall_mem_nil _⟩) rC2213
theorem pC2214 : scC22.TieOK qC2214 := PB.run_ok hC22 (List.forall_mem_nil _) rC2214
theorem pC2215 : scC22.TieOK qC2215 := PB.run_ok hC22 (List.forall_mem_nil _) rC2215
theorem pC2216 : scC22.TieOK qC2216 := PB.run_ok hC22 (List.forall_mem_nil _) rC2216
theorem pC2217 : scC22.TieOK qC2217 := PB.run_ok hC22 (List.forall_mem_nil _) rC2217
theorem pC2218 : scC22.TieOK qC2218 := PB.run_ok hC22 (List.forall_mem_nil _) rC2218
theorem pC2219 : scC22.TieOK qC2219 := PB.run_ok hC22 (List.forall_mem_nil _) rC2219
theorem pC2220 : scC22.TieOK qC2220 := PB.run_ok hC22 (List.forall_mem_nil _) rC2220
theorem pC2221 : scC22.TieOK qC2221 := PB.run_ok hC22 (List.forall_mem_nil _) rC2221
theorem pC2222 : scC22.TieOK qC2222 := PB.run_ok hC22 (List.forall_mem_nil _) rC2222
theorem pC2223 : scC22.TieOK qC2223 := PB.run_ok hC22 (List.forall_mem_nil _) rC2223
theorem pC2224 : scC22.TieOK qC2224 := PB.run_ok hC22 (List.forall_mem_nil _) rC2224
theorem pC2225 : scC22.TieOK qC2225 := PB.run_ok hC22 (List.forall_mem_nil _) rC2225
theorem pC2226 : scC22.TieOK qC2226 := PB.run_ok hC22 (List.forall_mem_nil _) rC2226
theorem pC2227 : scC22.TieOK qC2227 := PB.run_ok hC22 (List.forall_mem_nil _) rC2227
theorem pC2228 : scC22.TieOK qC2228 := PB.run_ok hC22 (List.forall_mem_nil _) rC2228
theorem pC2229 : scC22.TieOK qC2229 := PB.run_ok hC22 (List.forall_mem_nil _) rC2229
theorem pC2230 : scC22.TieOK qC2230 := PB.run_ok hC22 (List.forall_mem_nil _) rC2230
theorem pC2231 : scC22.TieOK qC2231 := PB.run_ok hC22 (List.forall_mem_nil _) rC2231
theorem pC2232 : scC22.TieOK qC2232 := PB.run_ok hC22 (List.forall_mem_nil _) rC2232
theorem pC2233 : scC22.TieOK qC2233 := PB.run_ok hC22 (List.forall_mem_nil _) rC2233
theorem pC2234 : scC22.TieOK qC2234 := PB.run_ok hC22 (List.forall_mem_nil _) rC2234
theorem pC2235 : scC22.TieOK qC2235 := PB.run_ok hC22 (List.forall_mem_nil _) rC2235
theorem pC2236 : scC22.TieOK qC2236 := PB.run_ok hC22 (List.forall_mem_nil _) rC2236
theorem pC2237 : scC22.TieOK qC2237 := PB.run_ok hC22 (List.forall_mem_nil _) rC2237
theorem pC2238 : scC22.TieOK qC2238 := PB.run_ok hC22 (List.forall_mem_nil _) rC2238
theorem pC2239 : scC22.TieOK qC2239 := PB.run_ok hC22 (List.forall_mem_cons.2 ⟨pC2238, List.forall_mem_nil _⟩) rC2239
theorem pC2240 : scC22.TieOK qC2240 := PB.run_ok hC22 (List.forall_mem_nil _) rC2240
theorem pC2241 : scC22.TieOK qC2241 := PB.run_ok hC22 (List.forall_mem_nil _) rC2241
theorem pC2242 : scC22.TieOK qC2242 := PB.run_ok hC22 (List.forall_mem_nil _) rC2242
theorem pC2243 : scC22.TieOK qC2243 := PB.run_ok hC22 (List.forall_mem_nil _) rC2243
theorem pC2244 : scC22.TieOK qC2244 := PB.run_ok hC22 (List.forall_mem_nil _) rC2244
theorem kC220 : scC22.Cl nC220 := SB.run_ok hC22 (List.forall_mem_nil _) (List.forall_mem_nil _) cC220
theorem kC221 : scC22.Cl nC221 := SB.run_ok hC22 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC221, List.forall_mem_cons.2 ⟨pC222, List.forall_mem_cons.2 ⟨pC223, List.forall_mem_cons.2 ⟨pC224, List.forall_mem_cons.2 ⟨pC225, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC221
theorem kC222 : scC22.Cl nC222 := SB.run_ok hC22 (List.forall_mem_cons.2 ⟨kC220, List.forall_mem_cons.2 ⟨kC221, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC220, List.forall_mem_nil _⟩) cC222
theorem kC223 : scC22.Cl nC223 := SB.run_ok hC22 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2223, List.forall_mem_cons.2 ⟨pC2224, List.forall_mem_cons.2 ⟨pC2225, List.forall_mem_cons.2 ⟨pC2226, List.forall_mem_nil _⟩⟩⟩⟩) cC223
theorem kC224 : scC22.Cl nC224 := SB.run_ok hC22 (List.forall_mem_cons.2 ⟨kC223, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC226, List.forall_mem_cons.2 ⟨pC227, List.forall_mem_cons.2 ⟨pC228, List.forall_mem_cons.2 ⟨pC229, List.forall_mem_cons.2 ⟨pC2210, List.forall_mem_cons.2 ⟨pC2211, List.forall_mem_cons.2 ⟨pC2213, List.forall_mem_cons.2 ⟨pC2214, List.forall_mem_cons.2 ⟨pC2215, List.forall_mem_cons.2 ⟨pC2216, List.forall_mem_cons.2 ⟨pC2217, List.forall_mem_cons.2 ⟨pC2218, List.forall_mem_cons.2 ⟨pC2219, List.forall_mem_cons.2 ⟨pC2220, List.forall_mem_cons.2 ⟨pC2221, List.forall_mem_cons.2 ⟨pC2222, List.forall_mem_cons.2 ⟨pC2227, List.forall_mem_cons.2 ⟨pC2228, List.forall_mem_cons.2 ⟨pC2229, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC224
theorem kC225 : scC22.Cl nC225 := SB.run_ok hC22 (List.forall_mem_nil _) (List.forall_mem_nil _) cC225
theorem kC226 : scC22.Cl (root true 36) := SB.run_ok hC22 (List.forall_mem_cons.2 ⟨kC222, List.forall_mem_cons.2 ⟨kC224, List.forall_mem_cons.2 ⟨kC225, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_nil _) cC226
theorem kC227 : scC22.Cl nC227 := SB.run_ok hC22 (List.forall_mem_nil _) (List.forall_mem_nil _) cC227
theorem kC228 : scC22.Cl nC228 := SB.run_ok hC22 (List.forall_mem_cons.2 ⟨kC227, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC2230, List.forall_mem_cons.2 ⟨pC2231, List.forall_mem_cons.2 ⟨pC2232, List.forall_mem_cons.2 ⟨pC2233, List.forall_mem_cons.2 ⟨pC2234, List.forall_mem_cons.2 ⟨pC2235, List.forall_mem_cons.2 ⟨pC2236, List.forall_mem_cons.2 ⟨pC2237, List.forall_mem_cons.2 ⟨pC2239, List.forall_mem_cons.2 ⟨pC2240, List.forall_mem_cons.2 ⟨pC2241, List.forall_mem_cons.2 ⟨pC2242, List.forall_mem_cons.2 ⟨pC2243, List.forall_mem_cons.2 ⟨pC2244, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC228
theorem kC229 : scC22.Cl (root false 36) := SB.run_ok hC22 (List.forall_mem_cons.2 ⟨kC228, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC229

/-- **Box C22.** -/
theorem boxC22 : BoxOK 461794883665 467292441805 2 :=
  runsC22.box (C := scC22) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC22.top 21667 36 138 = true by decide +kernel) kC226 kC229

end AK
