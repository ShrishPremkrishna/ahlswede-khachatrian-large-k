import AK.Boxes
import Cert.RC210
import Cert.RC211
import Cert.RC212
import Cert.RC213
import Cert.RC214
import Cert.RC215
import Cert.TC211
import Cert.TC212
import Cert.TC213

/-! # Box C21: biases from 0.4170000 to 0.4200000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC21 : RunsG tabC21 22046 bdC21 brC21 10 where
  half := halfC21
  bd := bdcC21
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC21⟩
  small := smallC21
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC211⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC212⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC213⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC214⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC215⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC216⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC217⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC218⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC219⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2110⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2111⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC2112⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC2113⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC2114⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC2115⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC2116⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC2117⟩
    exact ⟨170, 4, by omega, by omega, rowsC2118⟩
  len := lenC21
  cant := cantC21
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC21⟩
  fits := fitsC21
  pos := posC21

theorem hC21 : nth scC21.h 0 = 0 := by decide +kernel

theorem pC210 : scC21.TieOK qC210 := PB.run_ok hC21 (List.forall_mem_nil _) rC210
theorem pC211 : scC21.TieOK qC211 := PB.run_ok hC21 (List.forall_mem_nil _) rC211
theorem pC212 : scC21.TieOK qC212 := PB.run_ok hC21 (List.forall_mem_nil _) rC212
theorem pC213 : scC21.TieOK qC213 := PB.run_ok hC21 (List.forall_mem_nil _) rC213
theorem pC214 : scC21.TieOK qC214 := PB.run_ok hC21 (List.forall_mem_nil _) rC214
theorem pC215 : scC21.TieOK qC215 := PB.run_ok hC21 (List.forall_mem_nil _) rC215
theorem pC216 : scC21.TieOK qC216 := PB.run_ok hC21 (List.forall_mem_nil _) rC216
theorem pC217 : scC21.TieOK qC217 := PB.run_ok hC21 (List.forall_mem_nil _) rC217
theorem pC218 : scC21.TieOK qC218 := PB.run_ok hC21 (List.forall_mem_nil _) rC218
theorem pC219 : scC21.TieOK qC219 := PB.run_ok hC21 (List.forall_mem_cons.2 ⟨pC218, List.forall_mem_nil _⟩) rC219
theorem pC2110 : scC21.TieOK qC2110 := PB.run_ok hC21 (List.forall_mem_nil _) rC2110
theorem pC2111 : scC21.TieOK qC2111 := PB.run_ok hC21 (List.forall_mem_nil _) rC2111
theorem pC2112 : scC21.TieOK qC2112 := PB.run_ok hC21 (List.forall_mem_nil _) rC2112
theorem pC2113 : scC21.TieOK qC2113 := PB.run_ok hC21 (List.forall_mem_nil _) rC2113
theorem pC2114 : scC21.TieOK qC2114 := PB.run_ok hC21 (List.forall_mem_cons.2 ⟨pC2113, List.forall_mem_nil _⟩) rC2114
theorem pC2115 : scC21.TieOK qC2115 := PB.run_ok hC21 (List.forall_mem_nil _) rC2115
theorem pC2116 : scC21.TieOK qC2116 := PB.run_ok hC21 (List.forall_mem_nil _) rC2116
theorem pC2117 : scC21.TieOK qC2117 := PB.run_ok hC21 (List.forall_mem_nil _) rC2117
theorem pC2118 : scC21.TieOK qC2118 := PB.run_ok hC21 (List.forall_mem_nil _) rC2118
theorem pC2119 : scC21.TieOK qC2119 := PB.run_ok hC21 (List.forall_mem_nil _) rC2119
theorem pC2120 : scC21.TieOK qC2120 := PB.run_ok hC21 (List.forall_mem_nil _) rC2120
theorem pC2121 : scC21.TieOK qC2121 := PB.run_ok hC21 (List.forall_mem_nil _) rC2121
theorem pC2122 : scC21.TieOK qC2122 := PB.run_ok hC21 (List.forall_mem_nil _) rC2122
theorem pC2123 : scC21.TieOK qC2123 := PB.run_ok hC21 (List.forall_mem_nil _) rC2123
theorem pC2124 : scC21.TieOK qC2124 := PB.run_ok hC21 (List.forall_mem_nil _) rC2124
theorem pC2125 : scC21.TieOK qC2125 := PB.run_ok hC21 (List.forall_mem_nil _) rC2125
theorem pC2126 : scC21.TieOK qC2126 := PB.run_ok hC21 (List.forall_mem_nil _) rC2126
theorem pC2127 : scC21.TieOK qC2127 := PB.run_ok hC21 (List.forall_mem_nil _) rC2127
theorem pC2128 : scC21.TieOK qC2128 := PB.run_ok hC21 (List.forall_mem_nil _) rC2128
theorem pC2129 : scC21.TieOK qC2129 := PB.run_ok hC21 (List.forall_mem_nil _) rC2129
theorem pC2130 : scC21.TieOK qC2130 := PB.run_ok hC21 (List.forall_mem_nil _) rC2130
theorem pC2131 : scC21.TieOK qC2131 := PB.run_ok hC21 (List.forall_mem_nil _) rC2131
theorem pC2132 : scC21.TieOK qC2132 := PB.run_ok hC21 (List.forall_mem_nil _) rC2132
theorem pC2133 : scC21.TieOK qC2133 := PB.run_ok hC21 (List.forall_mem_nil _) rC2133
theorem pC2134 : scC21.TieOK qC2134 := PB.run_ok hC21 (List.forall_mem_nil _) rC2134
theorem pC2135 : scC21.TieOK qC2135 := PB.run_ok hC21 (List.forall_mem_nil _) rC2135
theorem pC2136 : scC21.TieOK qC2136 := PB.run_ok hC21 (List.forall_mem_nil _) rC2136
theorem pC2137 : scC21.TieOK qC2137 := PB.run_ok hC21 (List.forall_mem_nil _) rC2137
theorem pC2138 : scC21.TieOK qC2138 := PB.run_ok hC21 (List.forall_mem_nil _) rC2138
theorem pC2139 : scC21.TieOK qC2139 := PB.run_ok hC21 (List.forall_mem_nil _) rC2139
theorem pC2140 : scC21.TieOK qC2140 := PB.run_ok hC21 (List.forall_mem_nil _) rC2140
theorem pC2141 : scC21.TieOK qC2141 := PB.run_ok hC21 (List.forall_mem_nil _) rC2141
theorem pC2142 : scC21.TieOK qC2142 := PB.run_ok hC21 (List.forall_mem_nil _) rC2142
theorem pC2143 : scC21.TieOK qC2143 := PB.run_ok hC21 (List.forall_mem_nil _) rC2143
theorem pC2144 : scC21.TieOK qC2144 := PB.run_ok hC21 (List.forall_mem_nil _) rC2144
theorem pC2145 : scC21.TieOK qC2145 := PB.run_ok hC21 (List.forall_mem_nil _) rC2145
theorem pC2146 : scC21.TieOK qC2146 := PB.run_ok hC21 (List.forall_mem_nil _) rC2146
theorem pC2147 : scC21.TieOK qC2147 := PB.run_ok hC21 (List.forall_mem_nil _) rC2147
theorem pC2148 : scC21.TieOK qC2148 := PB.run_ok hC21 (List.forall_mem_nil _) rC2148
theorem pC2149 : scC21.TieOK qC2149 := PB.run_ok hC21 (List.forall_mem_nil _) rC2149
theorem pC2150 : scC21.TieOK qC2150 := PB.run_ok hC21 (List.forall_mem_nil _) rC2150
theorem pC2151 : scC21.TieOK qC2151 := PB.run_ok hC21 (List.forall_mem_nil _) rC2151
theorem pC2152 : scC21.TieOK qC2152 := PB.run_ok hC21 (List.forall_mem_nil _) rC2152
theorem pC2153 : scC21.TieOK qC2153 := PB.run_ok hC21 (List.forall_mem_nil _) rC2153
theorem pC2154 : scC21.TieOK qC2154 := PB.run_ok hC21 (List.forall_mem_nil _) rC2154
theorem pC2155 : scC21.TieOK qC2155 := PB.run_ok hC21 (List.forall_mem_nil _) rC2155
theorem pC2156 : scC21.TieOK qC2156 := PB.run_ok hC21 (List.forall_mem_cons.2 ⟨pC2155, List.forall_mem_nil _⟩) rC2156
theorem pC2157 : scC21.TieOK qC2157 := PB.run_ok hC21 (List.forall_mem_nil _) rC2157
theorem pC2158 : scC21.TieOK qC2158 := PB.run_ok hC21 (List.forall_mem_nil _) rC2158
theorem pC2159 : scC21.TieOK qC2159 := PB.run_ok hC21 (List.forall_mem_nil _) rC2159
theorem pC2160 : scC21.TieOK qC2160 := PB.run_ok hC21 (List.forall_mem_nil _) rC2160
theorem pC2161 : scC21.TieOK qC2161 := PB.run_ok hC21 (List.forall_mem_nil _) rC2161
theorem kC210 : scC21.Cl nC210 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_nil _) cC210
theorem kC211 : scC21.Cl nC211 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC212, List.forall_mem_cons.2 ⟨pC213, List.forall_mem_cons.2 ⟨pC214, List.forall_mem_cons.2 ⟨pC215, List.forall_mem_cons.2 ⟨pC216, List.forall_mem_cons.2 ⟨pC217, List.forall_mem_cons.2 ⟨pC219, List.forall_mem_cons.2 ⟨pC2110, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC211
theorem kC212 : scC21.Cl nC212 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_nil _) cC212
theorem kC213 : scC21.Cl nC213 := SB.run_ok hC21 (List.forall_mem_cons.2 ⟨kC212, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC213
theorem kC214 : scC21.Cl nC214 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_nil _) cC214
theorem kC215 : scC21.Cl nC215 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_nil _) cC215
theorem kC216 : scC21.Cl nC216 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_nil _) cC216
theorem kC217 : scC21.Cl nC217 := SB.run_ok hC21 (List.forall_mem_cons.2 ⟨kC213, List.forall_mem_cons.2 ⟨kC214, List.forall_mem_cons.2 ⟨kC215, List.forall_mem_cons.2 ⟨kC216, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_nil _) cC217
theorem kC218 : scC21.Cl nC218 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2112, List.forall_mem_cons.2 ⟨pC2114, List.forall_mem_cons.2 ⟨pC2115, List.forall_mem_cons.2 ⟨pC2116, List.forall_mem_cons.2 ⟨pC2117, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC218
theorem kC219 : scC21.Cl nC219 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2118, List.forall_mem_cons.2 ⟨pC2119, List.forall_mem_cons.2 ⟨pC2120, List.forall_mem_cons.2 ⟨pC2121, List.forall_mem_cons.2 ⟨pC2122, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC219
theorem kC2110 : scC21.Cl nC2110 := SB.run_ok hC21 (List.forall_mem_cons.2 ⟨kC218, List.forall_mem_cons.2 ⟨kC219, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC2111, List.forall_mem_cons.2 ⟨pC2123, List.forall_mem_cons.2 ⟨pC2124, List.forall_mem_cons.2 ⟨pC2125, List.forall_mem_cons.2 ⟨pC2126, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC2110
theorem kC2111 : scC21.Cl nC2111 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2127, List.forall_mem_cons.2 ⟨pC2128, List.forall_mem_cons.2 ⟨pC2129, List.forall_mem_cons.2 ⟨pC2130, List.forall_mem_cons.2 ⟨pC2131, List.forall_mem_cons.2 ⟨pC2132, List.forall_mem_cons.2 ⟨pC2133, List.forall_mem_cons.2 ⟨pC2134, List.forall_mem_cons.2 ⟨pC2135, List.forall_mem_cons.2 ⟨pC2136, List.forall_mem_cons.2 ⟨pC2137, List.forall_mem_cons.2 ⟨pC2138, List.forall_mem_cons.2 ⟨pC2139, List.forall_mem_cons.2 ⟨pC2140, List.forall_mem_cons.2 ⟨pC2141, List.forall_mem_cons.2 ⟨pC2142, List.forall_mem_cons.2 ⟨pC2143, List.forall_mem_cons.2 ⟨pC2144, List.forall_mem_cons.2 ⟨pC2145, List.forall_mem_cons.2 ⟨pC2146, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC2111
theorem kC2112 : scC21.Cl (root true 36) := SB.run_ok hC21 (List.forall_mem_cons.2 ⟨kC210, List.forall_mem_cons.2 ⟨kC211, List.forall_mem_cons.2 ⟨kC217, List.forall_mem_cons.2 ⟨kC2110, List.forall_mem_cons.2 ⟨kC2111, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC210, List.forall_mem_cons.2 ⟨pC211, List.forall_mem_nil _⟩⟩) cC2112
theorem kC2113 : scC21.Cl nC2113 := SB.run_ok hC21 (List.forall_mem_nil _) (List.forall_mem_nil _) cC2113
theorem kC2114 : scC21.Cl nC2114 := SB.run_ok hC21 (List.forall_mem_cons.2 ⟨kC2113, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC2147, List.forall_mem_cons.2 ⟨pC2148, List.forall_mem_cons.2 ⟨pC2149, List.forall_mem_cons.2 ⟨pC2150, List.forall_mem_cons.2 ⟨pC2151, List.forall_mem_cons.2 ⟨pC2152, List.forall_mem_cons.2 ⟨pC2153, List.forall_mem_cons.2 ⟨pC2154, List.forall_mem_cons.2 ⟨pC2156, List.forall_mem_cons.2 ⟨pC2157, List.forall_mem_cons.2 ⟨pC2158, List.forall_mem_cons.2 ⟨pC2159, List.forall_mem_cons.2 ⟨pC2160, List.forall_mem_cons.2 ⟨pC2161, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC2114
theorem kC2115 : scC21.Cl (root false 36) := SB.run_ok hC21 (List.forall_mem_cons.2 ⟨kC2114, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC2115

/-- **Box C21.** -/
theorem boxC21 : BoxOK 458496348782 461794883666 2 :=
  runsC21.box (C := scC21) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC21.top 22046 36 138 = true by decide +kernel) kC2112 kC2115

end AK
