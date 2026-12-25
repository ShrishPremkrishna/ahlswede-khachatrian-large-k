import AK.Boxes
import Cert.RC200
import Cert.RC201
import Cert.RC202
import Cert.RC203
import Cert.RC204
import Cert.RC205
import Cert.TC201
import Cert.TC202
import Cert.TC203
import Cert.TC204

/-! # Box C20: biases from 0.4145085 to 0.4170000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC20 : RunsG tabC20 22274 bdC20 brC20 10 where
  half := halfC20
  bd := bdcC20
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC20⟩
  small := smallC20
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC201⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC202⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC203⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC204⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC205⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC206⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC207⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC208⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC209⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC2010⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC2011⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC2012⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC2013⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC2014⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC2015⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC2016⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC2017⟩
    exact ⟨170, 4, by omega, by omega, rowsC2018⟩
  len := lenC20
  cant := cantC20
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC20⟩
  fits := fitsC20
  pos := posC20

theorem hC20 : nth scC20.h 0 = 0 := by decide +kernel

theorem pC200 : scC20.TieOK qC200 := PB.run_ok hC20 (List.forall_mem_nil _) rC200
theorem pC201 : scC20.TieOK qC201 := PB.run_ok hC20 (List.forall_mem_nil _) rC201
theorem pC202 : scC20.TieOK qC202 := PB.run_ok hC20 (List.forall_mem_nil _) rC202
theorem pC203 : scC20.TieOK qC203 := PB.run_ok hC20 (List.forall_mem_nil _) rC203
theorem pC204 : scC20.TieOK qC204 := PB.run_ok hC20 (List.forall_mem_nil _) rC204
theorem pC205 : scC20.TieOK qC205 := PB.run_ok hC20 (List.forall_mem_nil _) rC205
theorem pC206 : scC20.TieOK qC206 := PB.run_ok hC20 (List.forall_mem_nil _) rC206
theorem pC207 : scC20.TieOK qC207 := PB.run_ok hC20 (List.forall_mem_nil _) rC207
theorem pC208 : scC20.TieOK qC208 := PB.run_ok hC20 (List.forall_mem_nil _) rC208
theorem pC209 : scC20.TieOK qC209 := PB.run_ok hC20 (List.forall_mem_nil _) rC209
theorem pC2010 : scC20.TieOK qC2010 := PB.run_ok hC20 (List.forall_mem_nil _) rC2010
theorem pC2011 : scC20.TieOK qC2011 := PB.run_ok hC20 (List.forall_mem_nil _) rC2011
theorem pC2012 : scC20.TieOK qC2012 := PB.run_ok hC20 (List.forall_mem_nil _) rC2012
theorem pC2013 : scC20.TieOK qC2013 := PB.run_ok hC20 (List.forall_mem_nil _) rC2013
theorem pC2014 : scC20.TieOK qC2014 := PB.run_ok hC20 (List.forall_mem_nil _) rC2014
theorem pC2015 : scC20.TieOK qC2015 := PB.run_ok hC20 (List.forall_mem_nil _) rC2015
theorem pC2016 : scC20.TieOK qC2016 := PB.run_ok hC20 (List.forall_mem_nil _) rC2016
theorem pC2017 : scC20.TieOK qC2017 := PB.run_ok hC20 (List.forall_mem_nil _) rC2017
theorem pC2018 : scC20.TieOK qC2018 := PB.run_ok hC20 (List.forall_mem_nil _) rC2018
theorem pC2019 : scC20.TieOK qC2019 := PB.run_ok hC20 (List.forall_mem_cons.2 ⟨pC2018, List.forall_mem_nil _⟩) rC2019
theorem pC2020 : scC20.TieOK qC2020 := PB.run_ok hC20 (List.forall_mem_nil _) rC2020
theorem pC2021 : scC20.TieOK qC2021 := PB.run_ok hC20 (List.forall_mem_nil _) rC2021
theorem pC2022 : scC20.TieOK qC2022 := PB.run_ok hC20 (List.forall_mem_nil _) rC2022
theorem pC2023 : scC20.TieOK qC2023 := PB.run_ok hC20 (List.forall_mem_nil _) rC2023
theorem pC2024 : scC20.TieOK qC2024 := PB.run_ok hC20 (List.forall_mem_nil _) rC2024
theorem pC2025 : scC20.TieOK qC2025 := PB.run_ok hC20 (List.forall_mem_nil _) rC2025
theorem pC2026 : scC20.TieOK qC2026 := PB.run_ok hC20 (List.forall_mem_nil _) rC2026
theorem pC2027 : scC20.TieOK qC2027 := PB.run_ok hC20 (List.forall_mem_nil _) rC2027
theorem pC2028 : scC20.TieOK qC2028 := PB.run_ok hC20 (List.forall_mem_nil _) rC2028
theorem pC2029 : scC20.TieOK qC2029 := PB.run_ok hC20 (List.forall_mem_nil _) rC2029
theorem pC2030 : scC20.TieOK qC2030 := PB.run_ok hC20 (List.forall_mem_nil _) rC2030
theorem pC2031 : scC20.TieOK qC2031 := PB.run_ok hC20 (List.forall_mem_cons.2 ⟨pC2028, List.forall_mem_cons.2 ⟨pC2029, List.forall_mem_cons.2 ⟨pC2030, List.forall_mem_nil _⟩⟩⟩) rC2031
theorem pC2032 : scC20.TieOK qC2032 := PB.run_ok hC20 (List.forall_mem_nil _) rC2032
theorem pC2033 : scC20.TieOK qC2033 := PB.run_ok hC20 (List.forall_mem_nil _) rC2033
theorem pC2034 : scC20.TieOK qC2034 := PB.run_ok hC20 (List.forall_mem_nil _) rC2034
theorem pC2035 : scC20.TieOK qC2035 := PB.run_ok hC20 (List.forall_mem_nil _) rC2035
theorem pC2036 : scC20.TieOK qC2036 := PB.run_ok hC20 (List.forall_mem_nil _) rC2036
theorem pC2037 : scC20.TieOK qC2037 := PB.run_ok hC20 (List.forall_mem_nil _) rC2037
theorem pC2038 : scC20.TieOK qC2038 := PB.run_ok hC20 (List.forall_mem_nil _) rC2038
theorem pC2039 : scC20.TieOK qC2039 := PB.run_ok hC20 (List.forall_mem_nil _) rC2039
theorem pC2040 : scC20.TieOK qC2040 := PB.run_ok hC20 (List.forall_mem_nil _) rC2040
theorem pC2041 : scC20.TieOK qC2041 := PB.run_ok hC20 (List.forall_mem_nil _) rC2041
theorem pC2042 : scC20.TieOK qC2042 := PB.run_ok hC20 (List.forall_mem_nil _) rC2042
theorem pC2043 : scC20.TieOK qC2043 := PB.run_ok hC20 (List.forall_mem_nil _) rC2043
theorem pC2044 : scC20.TieOK qC2044 := PB.run_ok hC20 (List.forall_mem_nil _) rC2044
theorem pC2045 : scC20.TieOK qC2045 := PB.run_ok hC20 (List.forall_mem_nil _) rC2045
theorem pC2046 : scC20.TieOK qC2046 := PB.run_ok hC20 (List.forall_mem_nil _) rC2046
theorem pC2047 : scC20.TieOK qC2047 := PB.run_ok hC20 (List.forall_mem_nil _) rC2047
theorem pC2048 : scC20.TieOK qC2048 := PB.run_ok hC20 (List.forall_mem_nil _) rC2048
theorem pC2049 : scC20.TieOK qC2049 := PB.run_ok hC20 (List.forall_mem_nil _) rC2049
theorem pC2050 : scC20.TieOK qC2050 := PB.run_ok hC20 (List.forall_mem_nil _) rC2050
theorem pC2051 : scC20.TieOK qC2051 := PB.run_ok hC20 (List.forall_mem_nil _) rC2051
theorem pC2052 : scC20.TieOK qC2052 := PB.run_ok hC20 (List.forall_mem_nil _) rC2052
theorem pC2053 : scC20.TieOK qC2053 := PB.run_ok hC20 (List.forall_mem_nil _) rC2053
theorem pC2054 : scC20.TieOK qC2054 := PB.run_ok hC20 (List.forall_mem_nil _) rC2054
theorem pC2055 : scC20.TieOK qC2055 := PB.run_ok hC20 (List.forall_mem_nil _) rC2055
theorem pC2056 : scC20.TieOK qC2056 := PB.run_ok hC20 (List.forall_mem_nil _) rC2056
theorem pC2057 : scC20.TieOK qC2057 := PB.run_ok hC20 (List.forall_mem_nil _) rC2057
theorem pC2058 : scC20.TieOK qC2058 := PB.run_ok hC20 (List.forall_mem_nil _) rC2058
theorem pC2059 : scC20.TieOK qC2059 := PB.run_ok hC20 (List.forall_mem_nil _) rC2059
theorem pC2060 : scC20.TieOK qC2060 := PB.run_ok hC20 (List.forall_mem_nil _) rC2060
theorem pC2061 : scC20.TieOK qC2061 := PB.run_ok hC20 (List.forall_mem_nil _) rC2061
theorem pC2062 : scC20.TieOK qC2062 := PB.run_ok hC20 (List.forall_mem_nil _) rC2062
theorem pC2063 : scC20.TieOK qC2063 := PB.run_ok hC20 (List.forall_mem_nil _) rC2063
theorem pC2064 : scC20.TieOK qC2064 := PB.run_ok hC20 (List.forall_mem_nil _) rC2064
theorem pC2065 : scC20.TieOK qC2065 := PB.run_ok hC20 (List.forall_mem_nil _) rC2065
theorem pC2066 : scC20.TieOK qC2066 := PB.run_ok hC20 (List.forall_mem_nil _) rC2066
theorem pC2067 : scC20.TieOK qC2067 := PB.run_ok hC20 (List.forall_mem_nil _) rC2067
theorem pC2068 : scC20.TieOK qC2068 := PB.run_ok hC20 (List.forall_mem_nil _) rC2068
theorem pC2069 : scC20.TieOK qC2069 := PB.run_ok hC20 (List.forall_mem_nil _) rC2069
theorem pC2070 : scC20.TieOK qC2070 := PB.run_ok hC20 (List.forall_mem_nil _) rC2070
theorem pC2071 : scC20.TieOK qC2071 := PB.run_ok hC20 (List.forall_mem_nil _) rC2071
theorem pC2072 : scC20.TieOK qC2072 := PB.run_ok hC20 (List.forall_mem_nil _) rC2072
theorem pC2073 : scC20.TieOK qC2073 := PB.run_ok hC20 (List.forall_mem_nil _) rC2073
theorem pC2074 : scC20.TieOK qC2074 := PB.run_ok hC20 (List.forall_mem_nil _) rC2074
theorem pC2075 : scC20.TieOK qC2075 := PB.run_ok hC20 (List.forall_mem_nil _) rC2075
theorem pC2076 : scC20.TieOK qC2076 := PB.run_ok hC20 (List.forall_mem_nil _) rC2076
theorem pC2077 : scC20.TieOK qC2077 := PB.run_ok hC20 (List.forall_mem_nil _) rC2077
theorem pC2078 : scC20.TieOK qC2078 := PB.run_ok hC20 (List.forall_mem_nil _) rC2078
theorem pC2079 : scC20.TieOK qC2079 := PB.run_ok hC20 (List.forall_mem_nil _) rC2079
theorem pC2080 : scC20.TieOK qC2080 := PB.run_ok hC20 (List.forall_mem_nil _) rC2080
theorem pC2081 : scC20.TieOK qC2081 := PB.run_ok hC20 (List.forall_mem_nil _) rC2081
theorem pC2082 : scC20.TieOK qC2082 := PB.run_ok hC20 (List.forall_mem_nil _) rC2082
theorem pC2083 : scC20.TieOK qC2083 := PB.run_ok hC20 (List.forall_mem_nil _) rC2083
theorem pC2084 : scC20.TieOK qC2084 := PB.run_ok hC20 (List.forall_mem_nil _) rC2084
theorem pC2085 : scC20.TieOK qC2085 := PB.run_ok hC20 (List.forall_mem_nil _) rC2085
theorem pC2086 : scC20.TieOK qC2086 := PB.run_ok hC20 (List.forall_mem_nil _) rC2086
theorem pC2087 : scC20.TieOK qC2087 := PB.run_ok hC20 (List.forall_mem_nil _) rC2087
theorem pC2088 : scC20.TieOK qC2088 := PB.run_ok hC20 (List.forall_mem_nil _) rC2088
theorem pC2089 : scC20.TieOK qC2089 := PB.run_ok hC20 (List.forall_mem_nil _) rC2089
theorem pC2090 : scC20.TieOK qC2090 := PB.run_ok hC20 (List.forall_mem_nil _) rC2090
theorem pC2091 : scC20.TieOK qC2091 := PB.run_ok hC20 (List.forall_mem_nil _) rC2091
theorem pC2092 : scC20.TieOK qC2092 := PB.run_ok hC20 (List.forall_mem_nil _) rC2092
theorem pC2093 : scC20.TieOK qC2093 := PB.run_ok hC20 (List.forall_mem_nil _) rC2093
theorem pC2094 : scC20.TieOK qC2094 := PB.run_ok hC20 (List.forall_mem_cons.2 ⟨pC2092, List.forall_mem_cons.2 ⟨pC2093, List.forall_mem_nil _⟩⟩) rC2094
theorem pC2095 : scC20.TieOK qC2095 := PB.run_ok hC20 (List.forall_mem_nil _) rC2095
theorem pC2096 : scC20.TieOK qC2096 := PB.run_ok hC20 (List.forall_mem_nil _) rC2096
theorem pC2097 : scC20.TieOK qC2097 := PB.run_ok hC20 (List.forall_mem_nil _) rC2097
theorem pC2098 : scC20.TieOK qC2098 := PB.run_ok hC20 (List.forall_mem_nil _) rC2098
theorem pC2099 : scC20.TieOK qC2099 := PB.run_ok hC20 (List.forall_mem_nil _) rC2099
theorem pC20100 : scC20.TieOK qC20100 := PB.run_ok hC20 (List.forall_mem_nil _) rC20100
theorem pC20101 : scC20.TieOK qC20101 := PB.run_ok hC20 (List.forall_mem_nil _) rC20101
theorem pC20102 : scC20.TieOK qC20102 := PB.run_ok hC20 (List.forall_mem_nil _) rC20102
theorem pC20103 : scC20.TieOK qC20103 := PB.run_ok hC20 (List.forall_mem_nil _) rC20103
theorem pC20104 : scC20.TieOK qC20104 := PB.run_ok hC20 (List.forall_mem_nil _) rC20104
theorem pC20105 : scC20.TieOK qC20105 := PB.run_ok hC20 (List.forall_mem_nil _) rC20105
theorem pC20106 : scC20.TieOK qC20106 := PB.run_ok hC20 (List.forall_mem_nil _) rC20106
theorem pC20107 : scC20.TieOK qC20107 := PB.run_ok hC20 (List.forall_mem_nil _) rC20107
theorem pC20108 : scC20.TieOK qC20108 := PB.run_ok hC20 (List.forall_mem_nil _) rC20108
theorem pC20109 : scC20.TieOK qC20109 := PB.run_ok hC20 (List.forall_mem_cons.2 ⟨pC20107, List.forall_mem_cons.2 ⟨pC20108, List.forall_mem_nil _⟩⟩) rC20109
theorem pC20110 : scC20.TieOK qC20110 := PB.run_ok hC20 (List.forall_mem_nil _) rC20110
theorem pC20111 : scC20.TieOK qC20111 := PB.run_ok hC20 (List.forall_mem_nil _) rC20111
theorem pC20112 : scC20.TieOK qC20112 := PB.run_ok hC20 (List.forall_mem_nil _) rC20112
theorem pC20113 : scC20.TieOK qC20113 := PB.run_ok hC20 (List.forall_mem_nil _) rC20113
theorem pC20114 : scC20.TieOK qC20114 := PB.run_ok hC20 (List.forall_mem_nil _) rC20114
theorem kC200 : scC20.Cl nC200 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_nil _) cC200
theorem kC201 : scC20.Cl nC201 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC200, List.forall_mem_nil _⟩) cC201
theorem kC202 : scC20.Cl nC202 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC201, List.forall_mem_nil _⟩) cC202
theorem kC203 : scC20.Cl nC203 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC202, List.forall_mem_cons.2 ⟨pC203, List.forall_mem_cons.2 ⟨pC204, List.forall_mem_cons.2 ⟨pC205, List.forall_mem_cons.2 ⟨pC206, List.forall_mem_cons.2 ⟨pC207, List.forall_mem_cons.2 ⟨pC208, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC203
theorem kC204 : scC20.Cl nC204 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_nil _) cC204
theorem kC205 : scC20.Cl nC205 := SB.run_ok hC20 (List.forall_mem_cons.2 ⟨kC204, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC205
theorem kC206 : scC20.Cl nC206 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC209, List.forall_mem_cons.2 ⟨pC2010, List.forall_mem_cons.2 ⟨pC2011, List.forall_mem_nil _⟩⟩⟩) cC206
theorem kC207 : scC20.Cl nC207 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2012, List.forall_mem_cons.2 ⟨pC2013, List.forall_mem_cons.2 ⟨pC2014, List.forall_mem_cons.2 ⟨pC2015, List.forall_mem_cons.2 ⟨pC2016, List.forall_mem_cons.2 ⟨pC2017, List.forall_mem_cons.2 ⟨pC2019, List.forall_mem_cons.2 ⟨pC2020, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC207
theorem kC208 : scC20.Cl nC208 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_nil _) cC208
theorem kC209 : scC20.Cl nC209 := SB.run_ok hC20 (List.forall_mem_cons.2 ⟨kC208, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC2021, List.forall_mem_cons.2 ⟨pC2022, List.forall_mem_cons.2 ⟨pC2023, List.forall_mem_cons.2 ⟨pC2024, List.forall_mem_cons.2 ⟨pC2025, List.forall_mem_cons.2 ⟨pC2026, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC209
theorem kC2010 : scC20.Cl nC2010 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2027, List.forall_mem_cons.2 ⟨pC2031, List.forall_mem_nil _⟩⟩) cC2010
theorem kC2011 : scC20.Cl nC2011 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_nil _) cC2011
theorem kC2012 : scC20.Cl nC2012 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2032, List.forall_mem_cons.2 ⟨pC2033, List.forall_mem_cons.2 ⟨pC2034, List.forall_mem_cons.2 ⟨pC2035, List.forall_mem_cons.2 ⟨pC2036, List.forall_mem_cons.2 ⟨pC2037, List.forall_mem_cons.2 ⟨pC2038, List.forall_mem_cons.2 ⟨pC2039, List.forall_mem_cons.2 ⟨pC2040, List.forall_mem_cons.2 ⟨pC2041, List.forall_mem_cons.2 ⟨pC2042, List.forall_mem_cons.2 ⟨pC2043, List.forall_mem_cons.2 ⟨pC2044, List.forall_mem_cons.2 ⟨pC2045, List.forall_mem_cons.2 ⟨pC2046, List.forall_mem_cons.2 ⟨pC2047, List.forall_mem_cons.2 ⟨pC2048, List.forall_mem_cons.2 ⟨pC2049, List.forall_mem_cons.2 ⟨pC2050, List.forall_mem_cons.2 ⟨pC2051, List.forall_mem_cons.2 ⟨pC2052, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC2012
theorem kC2013 : scC20.Cl nC2013 := SB.run_ok hC20 (List.forall_mem_cons.2 ⟨kC200, List.forall_mem_cons.2 ⟨kC201, List.forall_mem_cons.2 ⟨kC202, List.forall_mem_cons.2 ⟨kC203, List.forall_mem_cons.2 ⟨kC205, List.forall_mem_cons.2 ⟨kC206, List.forall_mem_cons.2 ⟨kC207, List.forall_mem_cons.2 ⟨kC209, List.forall_mem_cons.2 ⟨kC2010, List.forall_mem_cons.2 ⟨kC2011, List.forall_mem_cons.2 ⟨kC2012, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC2053, List.forall_mem_cons.2 ⟨pC2054, List.forall_mem_cons.2 ⟨pC2055, List.forall_mem_cons.2 ⟨pC2056, List.forall_mem_cons.2 ⟨pC2057, List.forall_mem_cons.2 ⟨pC2058, List.forall_mem_cons.2 ⟨pC2059, List.forall_mem_cons.2 ⟨pC2060, List.forall_mem_cons.2 ⟨pC2061, List.forall_mem_cons.2 ⟨pC2062, List.forall_mem_cons.2 ⟨pC2063, List.forall_mem_cons.2 ⟨pC2064, List.forall_mem_cons.2 ⟨pC2065, List.forall_mem_cons.2 ⟨pC2066, List.forall_mem_cons.2 ⟨pC2067, List.forall_mem_cons.2 ⟨pC2068, List.forall_mem_cons.2 ⟨pC2069, List.forall_mem_cons.2 ⟨pC2070, List.forall_mem_cons.2 ⟨pC2071, List.forall_mem_cons.2 ⟨pC2072, List.forall_mem_cons.2 ⟨pC2073, List.forall_mem_cons.2 ⟨pC2074, List.forall_mem_cons.2 ⟨pC2075, List.forall_mem_cons.2 ⟨pC2076, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC2013
theorem kC2014 : scC20.Cl (root true 36) := SB.run_ok hC20 (List.forall_mem_cons.2 ⟨kC2013, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC2014
theorem kC2015 : scC20.Cl nC2015 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2077, List.forall_mem_cons.2 ⟨pC2078, List.forall_mem_cons.2 ⟨pC2079, List.forall_mem_cons.2 ⟨pC2080, List.forall_mem_cons.2 ⟨pC2081, List.forall_mem_cons.2 ⟨pC2082, List.forall_mem_cons.2 ⟨pC2083, List.forall_mem_cons.2 ⟨pC2084, List.forall_mem_cons.2 ⟨pC2085, List.forall_mem_cons.2 ⟨pC2086, List.forall_mem_cons.2 ⟨pC2087, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC2015
theorem kC2016 : scC20.Cl nC2016 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2088, List.forall_mem_cons.2 ⟨pC2089, List.forall_mem_cons.2 ⟨pC2090, List.forall_mem_cons.2 ⟨pC2091, List.forall_mem_cons.2 ⟨pC2094, List.forall_mem_cons.2 ⟨pC2095, List.forall_mem_cons.2 ⟨pC2096, List.forall_mem_cons.2 ⟨pC2097, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC2016
theorem kC2017 : scC20.Cl nC2017 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC2098, List.forall_mem_nil _⟩) cC2017
theorem kC2018 : scC20.Cl nC2018 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC20104, List.forall_mem_cons.2 ⟨pC20105, List.forall_mem_cons.2 ⟨pC20106, List.forall_mem_cons.2 ⟨pC20109, List.forall_mem_cons.2 ⟨pC20110, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC2018
theorem kC2019 : scC20.Cl nC2019 := SB.run_ok hC20 (List.forall_mem_nil _) (List.forall_mem_nil _) cC2019
theorem kC2020 : scC20.Cl nC2020 := SB.run_ok hC20 (List.forall_mem_cons.2 ⟨kC2015, List.forall_mem_cons.2 ⟨kC2016, List.forall_mem_cons.2 ⟨kC2017, List.forall_mem_cons.2 ⟨kC2018, List.forall_mem_cons.2 ⟨kC2019, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC2099, List.forall_mem_cons.2 ⟨pC20100, List.forall_mem_cons.2 ⟨pC20101, List.forall_mem_cons.2 ⟨pC20102, List.forall_mem_cons.2 ⟨pC20103, List.forall_mem_cons.2 ⟨pC20111, List.forall_mem_cons.2 ⟨pC20112, List.forall_mem_cons.2 ⟨pC20113, List.forall_mem_cons.2 ⟨pC20114, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC2020
theorem kC2021 : scC20.Cl (root false 36) := SB.run_ok hC20 (List.forall_mem_cons.2 ⟨kC2020, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC2021

/-- **Box C20.** -/
theorem boxC20 : BoxOK 455756938101 458496348783 2 :=
  runsC20.box (C := scC20) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC20.top 22274 36 138 = true by decide +kernel) kC2014 kC2021

end AK
