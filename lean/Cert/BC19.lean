import AK.Boxes
import Cert.RC190
import Cert.RC191
import Cert.RC192
import Cert.RC193
import Cert.RC194
import Cert.RC195
import Cert.TC191
import Cert.TC192
import Cert.TC193

/-! # Box C19: biases from 0.4125000 to 0.4145085, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC19 : RunsG tabC19 22233 bdC19 brC19 10 where
  half := halfC19
  bd := bdcC19
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC19⟩
  small := smallC19
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC191⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC192⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC193⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC194⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC195⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC196⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC197⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC198⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC199⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1910⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1911⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1912⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1913⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1914⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1915⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1916⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1917⟩
    exact ⟨170, 4, by omega, by omega, rowsC1918⟩
  len := lenC19
  cant := cantC19
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC19⟩
  fits := fitsC19
  pos := posC19

theorem hC19 : nth scC19.h 0 = 0 := by decide +kernel

theorem pC190 : scC19.TieOK qC190 := PB.run_ok hC19 (List.forall_mem_nil _) rC190
theorem pC191 : scC19.TieOK qC191 := PB.run_ok hC19 (List.forall_mem_nil _) rC191
theorem pC192 : scC19.TieOK qC192 := PB.run_ok hC19 (List.forall_mem_nil _) rC192
theorem pC193 : scC19.TieOK qC193 := PB.run_ok hC19 (List.forall_mem_nil _) rC193
theorem pC194 : scC19.TieOK qC194 := PB.run_ok hC19 (List.forall_mem_nil _) rC194
theorem pC195 : scC19.TieOK qC195 := PB.run_ok hC19 (List.forall_mem_nil _) rC195
theorem pC196 : scC19.TieOK qC196 := PB.run_ok hC19 (List.forall_mem_nil _) rC196
theorem pC197 : scC19.TieOK qC197 := PB.run_ok hC19 (List.forall_mem_nil _) rC197
theorem pC198 : scC19.TieOK qC198 := PB.run_ok hC19 (List.forall_mem_nil _) rC198
theorem pC199 : scC19.TieOK qC199 := PB.run_ok hC19 (List.forall_mem_nil _) rC199
theorem pC1910 : scC19.TieOK qC1910 := PB.run_ok hC19 (List.forall_mem_nil _) rC1910
theorem pC1911 : scC19.TieOK qC1911 := PB.run_ok hC19 (List.forall_mem_nil _) rC1911
theorem pC1912 : scC19.TieOK qC1912 := PB.run_ok hC19 (List.forall_mem_nil _) rC1912
theorem pC1913 : scC19.TieOK qC1913 := PB.run_ok hC19 (List.forall_mem_nil _) rC1913
theorem pC1914 : scC19.TieOK qC1914 := PB.run_ok hC19 (List.forall_mem_nil _) rC1914
theorem pC1915 : scC19.TieOK qC1915 := PB.run_ok hC19 (List.forall_mem_cons.2 ⟨pC1914, List.forall_mem_nil _⟩) rC1915
theorem pC1916 : scC19.TieOK qC1916 := PB.run_ok hC19 (List.forall_mem_nil _) rC1916
theorem pC1917 : scC19.TieOK qC1917 := PB.run_ok hC19 (List.forall_mem_nil _) rC1917
theorem pC1918 : scC19.TieOK qC1918 := PB.run_ok hC19 (List.forall_mem_nil _) rC1918
theorem pC1919 : scC19.TieOK qC1919 := PB.run_ok hC19 (List.forall_mem_nil _) rC1919
theorem pC1920 : scC19.TieOK qC1920 := PB.run_ok hC19 (List.forall_mem_nil _) rC1920
theorem pC1921 : scC19.TieOK qC1921 := PB.run_ok hC19 (List.forall_mem_nil _) rC1921
theorem pC1922 : scC19.TieOK qC1922 := PB.run_ok hC19 (List.forall_mem_nil _) rC1922
theorem pC1923 : scC19.TieOK qC1923 := PB.run_ok hC19 (List.forall_mem_nil _) rC1923
theorem pC1924 : scC19.TieOK qC1924 := PB.run_ok hC19 (List.forall_mem_nil _) rC1924
theorem pC1925 : scC19.TieOK qC1925 := PB.run_ok hC19 (List.forall_mem_nil _) rC1925
theorem pC1926 : scC19.TieOK qC1926 := PB.run_ok hC19 (List.forall_mem_nil _) rC1926
theorem pC1927 : scC19.TieOK qC1927 := PB.run_ok hC19 (List.forall_mem_nil _) rC1927
theorem pC1928 : scC19.TieOK qC1928 := PB.run_ok hC19 (List.forall_mem_nil _) rC1928
theorem pC1929 : scC19.TieOK qC1929 := PB.run_ok hC19 (List.forall_mem_nil _) rC1929
theorem pC1930 : scC19.TieOK qC1930 := PB.run_ok hC19 (List.forall_mem_nil _) rC1930
theorem pC1931 : scC19.TieOK qC1931 := PB.run_ok hC19 (List.forall_mem_nil _) rC1931
theorem pC1932 : scC19.TieOK qC1932 := PB.run_ok hC19 (List.forall_mem_cons.2 ⟨pC1929, List.forall_mem_cons.2 ⟨pC1930, List.forall_mem_cons.2 ⟨pC1931, List.forall_mem_nil _⟩⟩⟩) rC1932
theorem pC1933 : scC19.TieOK qC1933 := PB.run_ok hC19 (List.forall_mem_nil _) rC1933
theorem pC1934 : scC19.TieOK qC1934 := PB.run_ok hC19 (List.forall_mem_nil _) rC1934
theorem pC1935 : scC19.TieOK qC1935 := PB.run_ok hC19 (List.forall_mem_nil _) rC1935
theorem pC1936 : scC19.TieOK qC1936 := PB.run_ok hC19 (List.forall_mem_nil _) rC1936
theorem pC1937 : scC19.TieOK qC1937 := PB.run_ok hC19 (List.forall_mem_nil _) rC1937
theorem pC1938 : scC19.TieOK qC1938 := PB.run_ok hC19 (List.forall_mem_nil _) rC1938
theorem pC1939 : scC19.TieOK qC1939 := PB.run_ok hC19 (List.forall_mem_nil _) rC1939
theorem pC1940 : scC19.TieOK qC1940 := PB.run_ok hC19 (List.forall_mem_nil _) rC1940
theorem pC1941 : scC19.TieOK qC1941 := PB.run_ok hC19 (List.forall_mem_nil _) rC1941
theorem pC1942 : scC19.TieOK qC1942 := PB.run_ok hC19 (List.forall_mem_nil _) rC1942
theorem pC1943 : scC19.TieOK qC1943 := PB.run_ok hC19 (List.forall_mem_nil _) rC1943
theorem pC1944 : scC19.TieOK qC1944 := PB.run_ok hC19 (List.forall_mem_nil _) rC1944
theorem pC1945 : scC19.TieOK qC1945 := PB.run_ok hC19 (List.forall_mem_nil _) rC1945
theorem pC1946 : scC19.TieOK qC1946 := PB.run_ok hC19 (List.forall_mem_nil _) rC1946
theorem pC1947 : scC19.TieOK qC1947 := PB.run_ok hC19 (List.forall_mem_nil _) rC1947
theorem pC1948 : scC19.TieOK qC1948 := PB.run_ok hC19 (List.forall_mem_nil _) rC1948
theorem pC1949 : scC19.TieOK qC1949 := PB.run_ok hC19 (List.forall_mem_nil _) rC1949
theorem pC1950 : scC19.TieOK qC1950 := PB.run_ok hC19 (List.forall_mem_nil _) rC1950
theorem pC1951 : scC19.TieOK qC1951 := PB.run_ok hC19 (List.forall_mem_nil _) rC1951
theorem pC1952 : scC19.TieOK qC1952 := PB.run_ok hC19 (List.forall_mem_nil _) rC1952
theorem pC1953 : scC19.TieOK qC1953 := PB.run_ok hC19 (List.forall_mem_nil _) rC1953
theorem pC1954 : scC19.TieOK qC1954 := PB.run_ok hC19 (List.forall_mem_nil _) rC1954
theorem pC1955 : scC19.TieOK qC1955 := PB.run_ok hC19 (List.forall_mem_nil _) rC1955
theorem pC1956 : scC19.TieOK qC1956 := PB.run_ok hC19 (List.forall_mem_nil _) rC1956
theorem pC1957 : scC19.TieOK qC1957 := PB.run_ok hC19 (List.forall_mem_nil _) rC1957
theorem pC1958 : scC19.TieOK qC1958 := PB.run_ok hC19 (List.forall_mem_nil _) rC1958
theorem pC1959 : scC19.TieOK qC1959 := PB.run_ok hC19 (List.forall_mem_nil _) rC1959
theorem pC1960 : scC19.TieOK qC1960 := PB.run_ok hC19 (List.forall_mem_nil _) rC1960
theorem pC1961 : scC19.TieOK qC1961 := PB.run_ok hC19 (List.forall_mem_nil _) rC1961
theorem pC1962 : scC19.TieOK qC1962 := PB.run_ok hC19 (List.forall_mem_nil _) rC1962
theorem pC1963 : scC19.TieOK qC1963 := PB.run_ok hC19 (List.forall_mem_nil _) rC1963
theorem pC1964 : scC19.TieOK qC1964 := PB.run_ok hC19 (List.forall_mem_nil _) rC1964
theorem pC1965 : scC19.TieOK qC1965 := PB.run_ok hC19 (List.forall_mem_nil _) rC1965
theorem pC1966 : scC19.TieOK qC1966 := PB.run_ok hC19 (List.forall_mem_nil _) rC1966
theorem pC1967 : scC19.TieOK qC1967 := PB.run_ok hC19 (List.forall_mem_nil _) rC1967
theorem pC1968 : scC19.TieOK qC1968 := PB.run_ok hC19 (List.forall_mem_nil _) rC1968
theorem pC1969 : scC19.TieOK qC1969 := PB.run_ok hC19 (List.forall_mem_nil _) rC1969
theorem pC1970 : scC19.TieOK qC1970 := PB.run_ok hC19 (List.forall_mem_nil _) rC1970
theorem pC1971 : scC19.TieOK qC1971 := PB.run_ok hC19 (List.forall_mem_nil _) rC1971
theorem pC1972 : scC19.TieOK qC1972 := PB.run_ok hC19 (List.forall_mem_nil _) rC1972
theorem pC1973 : scC19.TieOK qC1973 := PB.run_ok hC19 (List.forall_mem_nil _) rC1973
theorem pC1974 : scC19.TieOK qC1974 := PB.run_ok hC19 (List.forall_mem_nil _) rC1974
theorem pC1975 : scC19.TieOK qC1975 := PB.run_ok hC19 (List.forall_mem_nil _) rC1975
theorem pC1976 : scC19.TieOK qC1976 := PB.run_ok hC19 (List.forall_mem_nil _) rC1976
theorem pC1977 : scC19.TieOK qC1977 := PB.run_ok hC19 (List.forall_mem_nil _) rC1977
theorem pC1978 : scC19.TieOK qC1978 := PB.run_ok hC19 (List.forall_mem_nil _) rC1978
theorem pC1979 : scC19.TieOK qC1979 := PB.run_ok hC19 (List.forall_mem_nil _) rC1979
theorem pC1980 : scC19.TieOK qC1980 := PB.run_ok hC19 (List.forall_mem_nil _) rC1980
theorem pC1981 : scC19.TieOK qC1981 := PB.run_ok hC19 (List.forall_mem_nil _) rC1981
theorem pC1982 : scC19.TieOK qC1982 := PB.run_ok hC19 (List.forall_mem_nil _) rC1982
theorem pC1983 : scC19.TieOK qC1983 := PB.run_ok hC19 (List.forall_mem_nil _) rC1983
theorem pC1984 : scC19.TieOK qC1984 := PB.run_ok hC19 (List.forall_mem_nil _) rC1984
theorem pC1985 : scC19.TieOK qC1985 := PB.run_ok hC19 (List.forall_mem_nil _) rC1985
theorem pC1986 : scC19.TieOK qC1986 := PB.run_ok hC19 (List.forall_mem_nil _) rC1986
theorem pC1987 : scC19.TieOK qC1987 := PB.run_ok hC19 (List.forall_mem_nil _) rC1987
theorem pC1988 : scC19.TieOK qC1988 := PB.run_ok hC19 (List.forall_mem_nil _) rC1988
theorem pC1989 : scC19.TieOK qC1989 := PB.run_ok hC19 (List.forall_mem_nil _) rC1989
theorem pC1990 : scC19.TieOK qC1990 := PB.run_ok hC19 (List.forall_mem_nil _) rC1990
theorem pC1991 : scC19.TieOK qC1991 := PB.run_ok hC19 (List.forall_mem_nil _) rC1991
theorem pC1992 : scC19.TieOK qC1992 := PB.run_ok hC19 (List.forall_mem_nil _) rC1992
theorem pC1993 : scC19.TieOK qC1993 := PB.run_ok hC19 (List.forall_mem_nil _) rC1993
theorem pC1994 : scC19.TieOK qC1994 := PB.run_ok hC19 (List.forall_mem_nil _) rC1994
theorem pC1995 : scC19.TieOK qC1995 := PB.run_ok hC19 (List.forall_mem_nil _) rC1995
theorem pC1996 : scC19.TieOK qC1996 := PB.run_ok hC19 (List.forall_mem_nil _) rC1996
theorem pC1997 : scC19.TieOK qC1997 := PB.run_ok hC19 (List.forall_mem_nil _) rC1997
theorem pC1998 : scC19.TieOK qC1998 := PB.run_ok hC19 (List.forall_mem_nil _) rC1998
theorem pC1999 : scC19.TieOK qC1999 := PB.run_ok hC19 (List.forall_mem_nil _) rC1999
theorem pC19100 : scC19.TieOK qC19100 := PB.run_ok hC19 (List.forall_mem_nil _) rC19100
theorem pC19101 : scC19.TieOK qC19101 := PB.run_ok hC19 (List.forall_mem_nil _) rC19101
theorem pC19102 : scC19.TieOK qC19102 := PB.run_ok hC19 (List.forall_mem_nil _) rC19102
theorem pC19103 : scC19.TieOK qC19103 := PB.run_ok hC19 (List.forall_mem_nil _) rC19103
theorem pC19104 : scC19.TieOK qC19104 := PB.run_ok hC19 (List.forall_mem_nil _) rC19104
theorem pC19105 : scC19.TieOK qC19105 := PB.run_ok hC19 (List.forall_mem_nil _) rC19105
theorem pC19106 : scC19.TieOK qC19106 := PB.run_ok hC19 (List.forall_mem_nil _) rC19106
theorem pC19107 : scC19.TieOK qC19107 := PB.run_ok hC19 (List.forall_mem_nil _) rC19107
theorem pC19108 : scC19.TieOK qC19108 := PB.run_ok hC19 (List.forall_mem_nil _) rC19108
theorem pC19109 : scC19.TieOK qC19109 := PB.run_ok hC19 (List.forall_mem_cons.2 ⟨pC19107, List.forall_mem_cons.2 ⟨pC19108, List.forall_mem_nil _⟩⟩) rC19109
theorem pC19110 : scC19.TieOK qC19110 := PB.run_ok hC19 (List.forall_mem_nil _) rC19110
theorem pC19111 : scC19.TieOK qC19111 := PB.run_ok hC19 (List.forall_mem_nil _) rC19111
theorem pC19112 : scC19.TieOK qC19112 := PB.run_ok hC19 (List.forall_mem_nil _) rC19112
theorem pC19113 : scC19.TieOK qC19113 := PB.run_ok hC19 (List.forall_mem_nil _) rC19113
theorem pC19114 : scC19.TieOK qC19114 := PB.run_ok hC19 (List.forall_mem_nil _) rC19114
theorem pC19115 : scC19.TieOK qC19115 := PB.run_ok hC19 (List.forall_mem_nil _) rC19115
theorem pC19116 : scC19.TieOK qC19116 := PB.run_ok hC19 (List.forall_mem_nil _) rC19116
theorem pC19117 : scC19.TieOK qC19117 := PB.run_ok hC19 (List.forall_mem_nil _) rC19117
theorem pC19118 : scC19.TieOK qC19118 := PB.run_ok hC19 (List.forall_mem_nil _) rC19118
theorem pC19119 : scC19.TieOK qC19119 := PB.run_ok hC19 (List.forall_mem_nil _) rC19119
theorem pC19120 : scC19.TieOK qC19120 := PB.run_ok hC19 (List.forall_mem_nil _) rC19120
theorem pC19121 : scC19.TieOK qC19121 := PB.run_ok hC19 (List.forall_mem_nil _) rC19121
theorem pC19122 : scC19.TieOK qC19122 := PB.run_ok hC19 (List.forall_mem_nil _) rC19122
theorem pC19123 : scC19.TieOK qC19123 := PB.run_ok hC19 (List.forall_mem_nil _) rC19123
theorem pC19124 : scC19.TieOK qC19124 := PB.run_ok hC19 (List.forall_mem_nil _) rC19124
theorem pC19125 : scC19.TieOK qC19125 := PB.run_ok hC19 (List.forall_mem_cons.2 ⟨pC19123, List.forall_mem_cons.2 ⟨pC19124, List.forall_mem_nil _⟩⟩) rC19125
theorem pC19126 : scC19.TieOK qC19126 := PB.run_ok hC19 (List.forall_mem_nil _) rC19126
theorem pC19127 : scC19.TieOK qC19127 := PB.run_ok hC19 (List.forall_mem_nil _) rC19127
theorem pC19128 : scC19.TieOK qC19128 := PB.run_ok hC19 (List.forall_mem_nil _) rC19128
theorem pC19129 : scC19.TieOK qC19129 := PB.run_ok hC19 (List.forall_mem_nil _) rC19129
theorem pC19130 : scC19.TieOK qC19130 := PB.run_ok hC19 (List.forall_mem_nil _) rC19130
theorem kC190 : scC19.Cl nC190 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_nil _) cC190
theorem kC191 : scC19.Cl nC191 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC190, List.forall_mem_cons.2 ⟨pC191, List.forall_mem_nil _⟩⟩) cC191
theorem kC192 : scC19.Cl nC192 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC192, List.forall_mem_nil _⟩) cC192
theorem kC193 : scC19.Cl nC193 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC193, List.forall_mem_cons.2 ⟨pC194, List.forall_mem_cons.2 ⟨pC195, List.forall_mem_cons.2 ⟨pC196, List.forall_mem_cons.2 ⟨pC197, List.forall_mem_cons.2 ⟨pC198, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC193
theorem kC194 : scC19.Cl nC194 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_nil _) cC194
theorem kC195 : scC19.Cl nC195 := SB.run_ok hC19 (List.forall_mem_cons.2 ⟨kC194, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC195
theorem kC196 : scC19.Cl nC196 := SB.run_ok hC19 (List.forall_mem_cons.2 ⟨kC190, List.forall_mem_cons.2 ⟨kC191, List.forall_mem_cons.2 ⟨kC192, List.forall_mem_cons.2 ⟨kC193, List.forall_mem_cons.2 ⟨kC195, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC196
theorem kC197 : scC19.Cl nC197 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC199, List.forall_mem_cons.2 ⟨pC1910, List.forall_mem_cons.2 ⟨pC1911, List.forall_mem_cons.2 ⟨pC1912, List.forall_mem_cons.2 ⟨pC1913, List.forall_mem_cons.2 ⟨pC1915, List.forall_mem_cons.2 ⟨pC1916, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC197
theorem kC198 : scC19.Cl nC198 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1917, List.forall_mem_cons.2 ⟨pC1918, List.forall_mem_cons.2 ⟨pC1919, List.forall_mem_cons.2 ⟨pC1920, List.forall_mem_cons.2 ⟨pC1921, List.forall_mem_cons.2 ⟨pC1922, List.forall_mem_cons.2 ⟨pC1923, List.forall_mem_cons.2 ⟨pC1924, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC198
theorem kC199 : scC19.Cl nC199 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1928, List.forall_mem_cons.2 ⟨pC1932, List.forall_mem_nil _⟩⟩) cC199
theorem kC1910 : scC19.Cl nC1910 := SB.run_ok hC19 (List.forall_mem_cons.2 ⟨kC199, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1925, List.forall_mem_cons.2 ⟨pC1926, List.forall_mem_cons.2 ⟨pC1927, List.forall_mem_nil _⟩⟩⟩) cC1910
theorem kC1911 : scC19.Cl nC1911 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1911
theorem kC1912 : scC19.Cl nC1912 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1933, List.forall_mem_cons.2 ⟨pC1934, List.forall_mem_cons.2 ⟨pC1935, List.forall_mem_cons.2 ⟨pC1936, List.forall_mem_cons.2 ⟨pC1937, List.forall_mem_cons.2 ⟨pC1938, List.forall_mem_cons.2 ⟨pC1939, List.forall_mem_cons.2 ⟨pC1940, List.forall_mem_cons.2 ⟨pC1941, List.forall_mem_cons.2 ⟨pC1942, List.forall_mem_cons.2 ⟨pC1943, List.forall_mem_cons.2 ⟨pC1944, List.forall_mem_cons.2 ⟨pC1945, List.forall_mem_cons.2 ⟨pC1946, List.forall_mem_cons.2 ⟨pC1947, List.forall_mem_cons.2 ⟨pC1948, List.forall_mem_cons.2 ⟨pC1949, List.forall_mem_cons.2 ⟨pC1950, List.forall_mem_cons.2 ⟨pC1951, List.forall_mem_cons.2 ⟨pC1952, List.forall_mem_cons.2 ⟨pC1953, List.forall_mem_cons.2 ⟨pC1954, List.forall_mem_cons.2 ⟨pC1955, List.forall_mem_cons.2 ⟨pC1956, List.forall_mem_cons.2 ⟨pC1957, List.forall_mem_cons.2 ⟨pC1958, List.forall_mem_cons.2 ⟨pC1959, List.forall_mem_cons.2 ⟨pC1960, List.forall_mem_cons.2 ⟨pC1961, List.forall_mem_cons.2 ⟨pC1962, List.forall_mem_cons.2 ⟨pC1963, List.forall_mem_cons.2 ⟨pC1964, List.forall_mem_cons.2 ⟨pC1965, List.forall_mem_cons.2 ⟨pC1966, List.forall_mem_cons.2 ⟨pC1967, List.forall_mem_cons.2 ⟨pC1968, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1912
theorem kC1913 : scC19.Cl (root true 36) := SB.run_ok hC19 (List.forall_mem_cons.2 ⟨kC196, List.forall_mem_cons.2 ⟨kC197, List.forall_mem_cons.2 ⟨kC198, List.forall_mem_cons.2 ⟨kC1910, List.forall_mem_cons.2 ⟨kC1911, List.forall_mem_cons.2 ⟨kC1912, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1969, List.forall_mem_cons.2 ⟨pC1970, List.forall_mem_cons.2 ⟨pC1971, List.forall_mem_cons.2 ⟨pC1972, List.forall_mem_cons.2 ⟨pC1973, List.forall_mem_cons.2 ⟨pC1974, List.forall_mem_cons.2 ⟨pC1975, List.forall_mem_cons.2 ⟨pC1976, List.forall_mem_cons.2 ⟨pC1977, List.forall_mem_cons.2 ⟨pC1978, List.forall_mem_cons.2 ⟨pC1979, List.forall_mem_cons.2 ⟨pC1980, List.forall_mem_cons.2 ⟨pC1981, List.forall_mem_cons.2 ⟨pC1982, List.forall_mem_cons.2 ⟨pC1983, List.forall_mem_cons.2 ⟨pC1984, List.forall_mem_cons.2 ⟨pC1985, List.forall_mem_cons.2 ⟨pC1986, List.forall_mem_cons.2 ⟨pC1987, List.forall_mem_cons.2 ⟨pC1988, List.forall_mem_cons.2 ⟨pC1989, List.forall_mem_cons.2 ⟨pC1990, List.forall_mem_cons.2 ⟨pC1991, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1913
theorem kC1914 : scC19.Cl nC1914 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1992, List.forall_mem_cons.2 ⟨pC1993, List.forall_mem_cons.2 ⟨pC1994, List.forall_mem_cons.2 ⟨pC1995, List.forall_mem_cons.2 ⟨pC1996, List.forall_mem_cons.2 ⟨pC1997, List.forall_mem_cons.2 ⟨pC1998, List.forall_mem_cons.2 ⟨pC1999, List.forall_mem_cons.2 ⟨pC19100, List.forall_mem_cons.2 ⟨pC19101, List.forall_mem_cons.2 ⟨pC19102, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1914
theorem kC1915 : scC19.Cl nC1915 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC19113, List.forall_mem_cons.2 ⟨pC19114, List.forall_mem_cons.2 ⟨pC19115, List.forall_mem_cons.2 ⟨pC19116, List.forall_mem_cons.2 ⟨pC19117, List.forall_mem_cons.2 ⟨pC19118, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC1915
theorem kC1916 : scC19.Cl nC1916 := SB.run_ok hC19 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC19119, List.forall_mem_cons.2 ⟨pC19120, List.forall_mem_cons.2 ⟨pC19121, List.forall_mem_cons.2 ⟨pC19122, List.forall_mem_cons.2 ⟨pC19125, List.forall_mem_cons.2 ⟨pC19126, List.forall_mem_cons.2 ⟨pC19127, List.forall_mem_cons.2 ⟨pC19128, List.forall_mem_cons.2 ⟨pC19129, List.forall_mem_cons.2 ⟨pC19130, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1916
theorem kC1917 : scC19.Cl nC1917 := SB.run_ok hC19 (List.forall_mem_cons.2 ⟨kC1914, List.forall_mem_cons.2 ⟨kC1915, List.forall_mem_cons.2 ⟨kC1916, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC19103, List.forall_mem_cons.2 ⟨pC19104, List.forall_mem_cons.2 ⟨pC19105, List.forall_mem_cons.2 ⟨pC19106, List.forall_mem_cons.2 ⟨pC19109, List.forall_mem_cons.2 ⟨pC19110, List.forall_mem_cons.2 ⟨pC19111, List.forall_mem_cons.2 ⟨pC19112, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1917
theorem kC1918 : scC19.Cl (root false 36) := SB.run_ok hC19 (List.forall_mem_cons.2 ⟨kC1917, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1918

/-- **Box C19.** -/
theorem boxC19 : BoxOK 453548546457 455756938102 2 :=
  runsC19.box (C := scC19) (x := 455756938102) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC19.top 22233 36 138 = true by decide +kernel) kC1913 kC1918

end AK
