import AK.Boxes
import Cert.RC090
import Cert.RC091
import Cert.RC092
import Cert.RC093
import Cert.RC094
import Cert.RC095
import Cert.RC096
import Cert.TC091
import Cert.TC092

/-! # Box C09: biases from 0.3840000 to 0.3880000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC09 : RunsG tabC09 21569 bdC09 brC09 10 where
  half := halfC09
  bd := bdcC09
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC09⟩
  small := smallC09
  rows := fun k hk => by
    have hk : k < 231 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC091⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC092⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC093⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC094⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC095⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC096⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC097⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC098⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC099⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC0910⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC0911⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC0912⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC0913⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC0914⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC0915⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC0916⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC0917⟩
    rcases Nat.lt_or_ge k 180 with h | h
    · exact ⟨170, 10, by omega, by omega, rowsC0918⟩
    rcases Nat.lt_or_ge k 190 with h | h
    · exact ⟨180, 10, by omega, by omega, rowsC0919⟩
    rcases Nat.lt_or_ge k 200 with h | h
    · exact ⟨190, 10, by omega, by omega, rowsC0920⟩
    rcases Nat.lt_or_ge k 210 with h | h
    · exact ⟨200, 10, by omega, by omega, rowsC0921⟩
    rcases Nat.lt_or_ge k 220 with h | h
    · exact ⟨210, 10, by omega, by omega, rowsC0922⟩
    rcases Nat.lt_or_ge k 230 with h | h
    · exact ⟨220, 10, by omega, by omega, rowsC0923⟩
    exact ⟨230, 1, by omega, by omega, rowsC0924⟩
  len := lenC09
  cant := cantC09
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC09⟩
  fits := fitsC09
  pos := posC09

theorem hC09 : nth scC09.h 0 = 0 := by decide +kernel

theorem pC090 : scC09.TieOK qC090 := PB.run_ok hC09 (List.forall_mem_nil _) rC090
theorem pC091 : scC09.TieOK qC091 := PB.run_ok hC09 (List.forall_mem_nil _) rC091
theorem pC092 : scC09.TieOK qC092 := PB.run_ok hC09 (List.forall_mem_nil _) rC092
theorem pC093 : scC09.TieOK qC093 := PB.run_ok hC09 (List.forall_mem_nil _) rC093
theorem pC094 : scC09.TieOK qC094 := PB.run_ok hC09 (List.forall_mem_nil _) rC094
theorem pC095 : scC09.TieOK qC095 := PB.run_ok hC09 (List.forall_mem_nil _) rC095
theorem pC096 : scC09.TieOK qC096 := PB.run_ok hC09 (List.forall_mem_cons.2 ⟨pC095, List.forall_mem_nil _⟩) rC096
theorem pC097 : scC09.TieOK qC097 := PB.run_ok hC09 (List.forall_mem_nil _) rC097
theorem pC098 : scC09.TieOK qC098 := PB.run_ok hC09 (List.forall_mem_nil _) rC098
theorem pC099 : scC09.TieOK qC099 := PB.run_ok hC09 (List.forall_mem_nil _) rC099
theorem pC0910 : scC09.TieOK qC0910 := PB.run_ok hC09 (List.forall_mem_nil _) rC0910
theorem pC0911 : scC09.TieOK qC0911 := PB.run_ok hC09 (List.forall_mem_nil _) rC0911
theorem pC0912 : scC09.TieOK qC0912 := PB.run_ok hC09 (List.forall_mem_nil _) rC0912
theorem pC0913 : scC09.TieOK qC0913 := PB.run_ok hC09 (List.forall_mem_nil _) rC0913
theorem pC0914 : scC09.TieOK qC0914 := PB.run_ok hC09 (List.forall_mem_nil _) rC0914
theorem pC0915 : scC09.TieOK qC0915 := PB.run_ok hC09 (List.forall_mem_nil _) rC0915
theorem pC0916 : scC09.TieOK qC0916 := PB.run_ok hC09 (List.forall_mem_cons.2 ⟨pC0915, List.forall_mem_nil _⟩) rC0916
theorem pC0917 : scC09.TieOK qC0917 := PB.run_ok hC09 (List.forall_mem_nil _) rC0917
theorem pC0918 : scC09.TieOK qC0918 := PB.run_ok hC09 (List.forall_mem_nil _) rC0918
theorem pC0919 : scC09.TieOK qC0919 := PB.run_ok hC09 (List.forall_mem_nil _) rC0919
theorem pC0920 : scC09.TieOK qC0920 := PB.run_ok hC09 (List.forall_mem_nil _) rC0920
theorem pC0921 : scC09.TieOK qC0921 := PB.run_ok hC09 (List.forall_mem_nil _) rC0921
theorem pC0922 : scC09.TieOK qC0922 := PB.run_ok hC09 (List.forall_mem_nil _) rC0922
theorem pC0923 : scC09.TieOK qC0923 := PB.run_ok hC09 (List.forall_mem_nil _) rC0923
theorem pC0924 : scC09.TieOK qC0924 := PB.run_ok hC09 (List.forall_mem_nil _) rC0924
theorem pC0925 : scC09.TieOK qC0925 := PB.run_ok hC09 (List.forall_mem_nil _) rC0925
theorem pC0926 : scC09.TieOK qC0926 := PB.run_ok hC09 (List.forall_mem_nil _) rC0926
theorem pC0927 : scC09.TieOK qC0927 := PB.run_ok hC09 (List.forall_mem_nil _) rC0927
theorem pC0928 : scC09.TieOK qC0928 := PB.run_ok hC09 (List.forall_mem_nil _) rC0928
theorem pC0929 : scC09.TieOK qC0929 := PB.run_ok hC09 (List.forall_mem_nil _) rC0929
theorem pC0930 : scC09.TieOK qC0930 := PB.run_ok hC09 (List.forall_mem_nil _) rC0930
theorem pC0931 : scC09.TieOK qC0931 := PB.run_ok hC09 (List.forall_mem_nil _) rC0931
theorem pC0932 : scC09.TieOK qC0932 := PB.run_ok hC09 (List.forall_mem_nil _) rC0932
theorem pC0933 : scC09.TieOK qC0933 := PB.run_ok hC09 (List.forall_mem_cons.2 ⟨pC0930, List.forall_mem_cons.2 ⟨pC0931, List.forall_mem_cons.2 ⟨pC0932, List.forall_mem_nil _⟩⟩⟩) rC0933
theorem pC0934 : scC09.TieOK qC0934 := PB.run_ok hC09 (List.forall_mem_nil _) rC0934
theorem pC0935 : scC09.TieOK qC0935 := PB.run_ok hC09 (List.forall_mem_nil _) rC0935
theorem pC0936 : scC09.TieOK qC0936 := PB.run_ok hC09 (List.forall_mem_nil _) rC0936
theorem pC0937 : scC09.TieOK qC0937 := PB.run_ok hC09 (List.forall_mem_nil _) rC0937
theorem pC0938 : scC09.TieOK qC0938 := PB.run_ok hC09 (List.forall_mem_nil _) rC0938
theorem pC0939 : scC09.TieOK qC0939 := PB.run_ok hC09 (List.forall_mem_nil _) rC0939
theorem pC0940 : scC09.TieOK qC0940 := PB.run_ok hC09 (List.forall_mem_nil _) rC0940
theorem pC0941 : scC09.TieOK qC0941 := PB.run_ok hC09 (List.forall_mem_nil _) rC0941
theorem pC0942 : scC09.TieOK qC0942 := PB.run_ok hC09 (List.forall_mem_nil _) rC0942
theorem pC0943 : scC09.TieOK qC0943 := PB.run_ok hC09 (List.forall_mem_nil _) rC0943
theorem pC0944 : scC09.TieOK qC0944 := PB.run_ok hC09 (List.forall_mem_nil _) rC0944
theorem pC0945 : scC09.TieOK qC0945 := PB.run_ok hC09 (List.forall_mem_nil _) rC0945
theorem pC0946 : scC09.TieOK qC0946 := PB.run_ok hC09 (List.forall_mem_nil _) rC0946
theorem pC0947 : scC09.TieOK qC0947 := PB.run_ok hC09 (List.forall_mem_nil _) rC0947
theorem pC0948 : scC09.TieOK qC0948 := PB.run_ok hC09 (List.forall_mem_nil _) rC0948
theorem pC0949 : scC09.TieOK qC0949 := PB.run_ok hC09 (List.forall_mem_nil _) rC0949
theorem pC0950 : scC09.TieOK qC0950 := PB.run_ok hC09 (List.forall_mem_nil _) rC0950
theorem pC0951 : scC09.TieOK qC0951 := PB.run_ok hC09 (List.forall_mem_nil _) rC0951
theorem pC0952 : scC09.TieOK qC0952 := PB.run_ok hC09 (List.forall_mem_nil _) rC0952
theorem pC0953 : scC09.TieOK qC0953 := PB.run_ok hC09 (List.forall_mem_nil _) rC0953
theorem pC0954 : scC09.TieOK qC0954 := PB.run_ok hC09 (List.forall_mem_nil _) rC0954
theorem pC0955 : scC09.TieOK qC0955 := PB.run_ok hC09 (List.forall_mem_nil _) rC0955
theorem pC0956 : scC09.TieOK qC0956 := PB.run_ok hC09 (List.forall_mem_nil _) rC0956
theorem pC0957 : scC09.TieOK qC0957 := PB.run_ok hC09 (List.forall_mem_nil _) rC0957
theorem pC0958 : scC09.TieOK qC0958 := PB.run_ok hC09 (List.forall_mem_nil _) rC0958
theorem pC0959 : scC09.TieOK qC0959 := PB.run_ok hC09 (List.forall_mem_nil _) rC0959
theorem pC0960 : scC09.TieOK qC0960 := PB.run_ok hC09 (List.forall_mem_nil _) rC0960
theorem pC0961 : scC09.TieOK qC0961 := PB.run_ok hC09 (List.forall_mem_nil _) rC0961
theorem pC0962 : scC09.TieOK qC0962 := PB.run_ok hC09 (List.forall_mem_nil _) rC0962
theorem pC0963 : scC09.TieOK qC0963 := PB.run_ok hC09 (List.forall_mem_nil _) rC0963
theorem pC0964 : scC09.TieOK qC0964 := PB.run_ok hC09 (List.forall_mem_nil _) rC0964
theorem pC0965 : scC09.TieOK qC0965 := PB.run_ok hC09 (List.forall_mem_nil _) rC0965
theorem pC0966 : scC09.TieOK qC0966 := PB.run_ok hC09 (List.forall_mem_nil _) rC0966
theorem pC0967 : scC09.TieOK qC0967 := PB.run_ok hC09 (List.forall_mem_nil _) rC0967
theorem pC0968 : scC09.TieOK qC0968 := PB.run_ok hC09 (List.forall_mem_nil _) rC0968
theorem pC0969 : scC09.TieOK qC0969 := PB.run_ok hC09 (List.forall_mem_nil _) rC0969
theorem pC0970 : scC09.TieOK qC0970 := PB.run_ok hC09 (List.forall_mem_nil _) rC0970
theorem pC0971 : scC09.TieOK qC0971 := PB.run_ok hC09 (List.forall_mem_nil _) rC0971
theorem pC0972 : scC09.TieOK qC0972 := PB.run_ok hC09 (List.forall_mem_nil _) rC0972
theorem pC0973 : scC09.TieOK qC0973 := PB.run_ok hC09 (List.forall_mem_nil _) rC0973
theorem pC0974 : scC09.TieOK qC0974 := PB.run_ok hC09 (List.forall_mem_nil _) rC0974
theorem pC0975 : scC09.TieOK qC0975 := PB.run_ok hC09 (List.forall_mem_nil _) rC0975
theorem pC0976 : scC09.TieOK qC0976 := PB.run_ok hC09 (List.forall_mem_nil _) rC0976
theorem pC0977 : scC09.TieOK qC0977 := PB.run_ok hC09 (List.forall_mem_nil _) rC0977
theorem pC0978 : scC09.TieOK qC0978 := PB.run_ok hC09 (List.forall_mem_nil _) rC0978
theorem pC0979 : scC09.TieOK qC0979 := PB.run_ok hC09 (List.forall_mem_nil _) rC0979
theorem pC0980 : scC09.TieOK qC0980 := PB.run_ok hC09 (List.forall_mem_nil _) rC0980
theorem pC0981 : scC09.TieOK qC0981 := PB.run_ok hC09 (List.forall_mem_nil _) rC0981
theorem pC0982 : scC09.TieOK qC0982 := PB.run_ok hC09 (List.forall_mem_nil _) rC0982
theorem pC0983 : scC09.TieOK qC0983 := PB.run_ok hC09 (List.forall_mem_nil _) rC0983
theorem pC0984 : scC09.TieOK qC0984 := PB.run_ok hC09 (List.forall_mem_nil _) rC0984
theorem pC0985 : scC09.TieOK qC0985 := PB.run_ok hC09 (List.forall_mem_nil _) rC0985
theorem pC0986 : scC09.TieOK qC0986 := PB.run_ok hC09 (List.forall_mem_nil _) rC0986
theorem pC0987 : scC09.TieOK qC0987 := PB.run_ok hC09 (List.forall_mem_nil _) rC0987
theorem pC0988 : scC09.TieOK qC0988 := PB.run_ok hC09 (List.forall_mem_nil _) rC0988
theorem pC0989 : scC09.TieOK qC0989 := PB.run_ok hC09 (List.forall_mem_nil _) rC0989
theorem pC0990 : scC09.TieOK qC0990 := PB.run_ok hC09 (List.forall_mem_nil _) rC0990
theorem pC0991 : scC09.TieOK qC0991 := PB.run_ok hC09 (List.forall_mem_nil _) rC0991
theorem pC0992 : scC09.TieOK qC0992 := PB.run_ok hC09 (List.forall_mem_nil _) rC0992
theorem pC0993 : scC09.TieOK qC0993 := PB.run_ok hC09 (List.forall_mem_nil _) rC0993
theorem pC0994 : scC09.TieOK qC0994 := PB.run_ok hC09 (List.forall_mem_nil _) rC0994
theorem pC0995 : scC09.TieOK qC0995 := PB.run_ok hC09 (List.forall_mem_nil _) rC0995
theorem pC0996 : scC09.TieOK qC0996 := PB.run_ok hC09 (List.forall_mem_nil _) rC0996
theorem pC0997 : scC09.TieOK qC0997 := PB.run_ok hC09 (List.forall_mem_nil _) rC0997
theorem pC0998 : scC09.TieOK qC0998 := PB.run_ok hC09 (List.forall_mem_nil _) rC0998
theorem pC0999 : scC09.TieOK qC0999 := PB.run_ok hC09 (List.forall_mem_nil _) rC0999
theorem pC09100 : scC09.TieOK qC09100 := PB.run_ok hC09 (List.forall_mem_nil _) rC09100
theorem pC09101 : scC09.TieOK qC09101 := PB.run_ok hC09 (List.forall_mem_nil _) rC09101
theorem pC09102 : scC09.TieOK qC09102 := PB.run_ok hC09 (List.forall_mem_nil _) rC09102
theorem pC09103 : scC09.TieOK qC09103 := PB.run_ok hC09 (List.forall_mem_nil _) rC09103
theorem pC09104 : scC09.TieOK qC09104 := PB.run_ok hC09 (List.forall_mem_nil _) rC09104
theorem pC09105 : scC09.TieOK qC09105 := PB.run_ok hC09 (List.forall_mem_cons.2 ⟨pC09103, List.forall_mem_cons.2 ⟨pC09104, List.forall_mem_nil _⟩⟩) rC09105
theorem pC09106 : scC09.TieOK qC09106 := PB.run_ok hC09 (List.forall_mem_nil _) rC09106
theorem pC09107 : scC09.TieOK qC09107 := PB.run_ok hC09 (List.forall_mem_nil _) rC09107
theorem pC09108 : scC09.TieOK qC09108 := PB.run_ok hC09 (List.forall_mem_nil _) rC09108
theorem pC09109 : scC09.TieOK qC09109 := PB.run_ok hC09 (List.forall_mem_nil _) rC09109
theorem kC090 : scC09.Cl nC090 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_nil _) cC090
theorem kC091 : scC09.Cl nC091 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC091, List.forall_mem_cons.2 ⟨pC092, List.forall_mem_cons.2 ⟨pC093, List.forall_mem_cons.2 ⟨pC094, List.forall_mem_cons.2 ⟨pC096, List.forall_mem_cons.2 ⟨pC097, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC091
theorem kC092 : scC09.Cl nC092 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_nil _) cC092
theorem kC093 : scC09.Cl nC093 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_nil _) cC093
theorem kC094 : scC09.Cl nC094 := SB.run_ok hC09 (List.forall_mem_cons.2 ⟨kC093, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC094
theorem kC095 : scC09.Cl nC095 := SB.run_ok hC09 (List.forall_mem_cons.2 ⟨kC090, List.forall_mem_cons.2 ⟨kC091, List.forall_mem_cons.2 ⟨kC092, List.forall_mem_cons.2 ⟨kC094, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC090, List.forall_mem_cons.2 ⟨pC098, List.forall_mem_nil _⟩⟩) cC095
theorem kC096 : scC09.Cl nC096 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_nil _) cC096
theorem kC097 : scC09.Cl nC097 := SB.run_ok hC09 (List.forall_mem_cons.2 ⟨kC096, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC099, List.forall_mem_cons.2 ⟨pC0910, List.forall_mem_cons.2 ⟨pC0911, List.forall_mem_cons.2 ⟨pC0912, List.forall_mem_cons.2 ⟨pC0913, List.forall_mem_cons.2 ⟨pC0914, List.forall_mem_cons.2 ⟨pC0916, List.forall_mem_cons.2 ⟨pC0917, List.forall_mem_cons.2 ⟨pC0918, List.forall_mem_cons.2 ⟨pC0919, List.forall_mem_cons.2 ⟨pC0920, List.forall_mem_cons.2 ⟨pC0921, List.forall_mem_cons.2 ⟨pC0922, List.forall_mem_cons.2 ⟨pC0923, List.forall_mem_cons.2 ⟨pC0924, List.forall_mem_cons.2 ⟨pC0925, List.forall_mem_cons.2 ⟨pC0926, List.forall_mem_cons.2 ⟨pC0927, List.forall_mem_cons.2 ⟨pC0928, List.forall_mem_cons.2 ⟨pC0929, List.forall_mem_cons.2 ⟨pC0933, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC097
theorem kC098 : scC09.Cl nC098 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0962, List.forall_mem_cons.2 ⟨pC0963, List.forall_mem_cons.2 ⟨pC0964, List.forall_mem_cons.2 ⟨pC0965, List.forall_mem_cons.2 ⟨pC0966, List.forall_mem_cons.2 ⟨pC0967, List.forall_mem_cons.2 ⟨pC0968, List.forall_mem_cons.2 ⟨pC0969, List.forall_mem_cons.2 ⟨pC0970, List.forall_mem_cons.2 ⟨pC0971, List.forall_mem_cons.2 ⟨pC0972, List.forall_mem_cons.2 ⟨pC0973, List.forall_mem_cons.2 ⟨pC0974, List.forall_mem_cons.2 ⟨pC0975, List.forall_mem_cons.2 ⟨pC0976, List.forall_mem_cons.2 ⟨pC0977, List.forall_mem_cons.2 ⟨pC0978, List.forall_mem_cons.2 ⟨pC0979, List.forall_mem_cons.2 ⟨pC0980, List.forall_mem_cons.2 ⟨pC0981, List.forall_mem_cons.2 ⟨pC0982, List.forall_mem_cons.2 ⟨pC0983, List.forall_mem_cons.2 ⟨pC0984, List.forall_mem_cons.2 ⟨pC0985, List.forall_mem_cons.2 ⟨pC0986, List.forall_mem_cons.2 ⟨pC0987, List.forall_mem_cons.2 ⟨pC0988, List.forall_mem_cons.2 ⟨pC0989, List.forall_mem_cons.2 ⟨pC0990, List.forall_mem_cons.2 ⟨pC0991, List.forall_mem_cons.2 ⟨pC0992, List.forall_mem_cons.2 ⟨pC0993, List.forall_mem_cons.2 ⟨pC0994, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC098
theorem kC099 : scC09.Cl nC099 := SB.run_ok hC09 (List.forall_mem_cons.2 ⟨kC098, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC0934, List.forall_mem_cons.2 ⟨pC0935, List.forall_mem_cons.2 ⟨pC0936, List.forall_mem_cons.2 ⟨pC0937, List.forall_mem_cons.2 ⟨pC0938, List.forall_mem_cons.2 ⟨pC0939, List.forall_mem_cons.2 ⟨pC0940, List.forall_mem_cons.2 ⟨pC0941, List.forall_mem_cons.2 ⟨pC0942, List.forall_mem_cons.2 ⟨pC0943, List.forall_mem_cons.2 ⟨pC0944, List.forall_mem_cons.2 ⟨pC0945, List.forall_mem_cons.2 ⟨pC0946, List.forall_mem_cons.2 ⟨pC0947, List.forall_mem_cons.2 ⟨pC0948, List.forall_mem_cons.2 ⟨pC0949, List.forall_mem_cons.2 ⟨pC0950, List.forall_mem_cons.2 ⟨pC0951, List.forall_mem_cons.2 ⟨pC0952, List.forall_mem_cons.2 ⟨pC0953, List.forall_mem_cons.2 ⟨pC0954, List.forall_mem_cons.2 ⟨pC0955, List.forall_mem_cons.2 ⟨pC0956, List.forall_mem_cons.2 ⟨pC0957, List.forall_mem_cons.2 ⟨pC0958, List.forall_mem_cons.2 ⟨pC0959, List.forall_mem_cons.2 ⟨pC0960, List.forall_mem_cons.2 ⟨pC0961, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC099
theorem kC0910 : scC09.Cl (root true 36) := SB.run_ok hC09 (List.forall_mem_cons.2 ⟨kC095, List.forall_mem_cons.2 ⟨kC097, List.forall_mem_cons.2 ⟨kC099, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_nil _) cC0910
theorem kC0911 : scC09.Cl nC0911 := SB.run_ok hC09 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC0995, List.forall_mem_cons.2 ⟨pC0996, List.forall_mem_cons.2 ⟨pC0997, List.forall_mem_cons.2 ⟨pC0998, List.forall_mem_cons.2 ⟨pC0999, List.forall_mem_cons.2 ⟨pC09100, List.forall_mem_cons.2 ⟨pC09101, List.forall_mem_cons.2 ⟨pC09102, List.forall_mem_cons.2 ⟨pC09105, List.forall_mem_cons.2 ⟨pC09106, List.forall_mem_cons.2 ⟨pC09107, List.forall_mem_cons.2 ⟨pC09108, List.forall_mem_cons.2 ⟨pC09109, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC0911
theorem kC0912 : scC09.Cl (root false 36) := SB.run_ok hC09 (List.forall_mem_cons.2 ⟨kC0911, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC0912

/-- **Box C09.** -/
theorem boxC09 : BoxOK 422212465065 426610511578 0 :=
  runsC09.box (C := scC09) (x := 426610511578) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC09.top 21569 36 184 = true by decide +kernel) kC0910 kC0912

end AK
