import AK.Boxes
import Cert.RC100
import Cert.RC101
import Cert.RC102
import Cert.RC103
import Cert.RC104
import Cert.RC105
import Cert.TC101
import Cert.TC102
import Cert.TC103
import Cert.TC104

/-! # Box C10: biases from 0.3880000 to 0.3910000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC10 : RunsG tabC10 21942 bdC10 brC10 10 where
  half := halfC10
  bd := bdcC10
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC10⟩
  small := smallC10
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC101⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC102⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC103⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC104⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC105⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC106⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC107⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC108⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC109⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1010⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1011⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1012⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1013⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1014⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1015⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1016⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1017⟩
    exact ⟨170, 4, by omega, by omega, rowsC1018⟩
  len := lenC10
  cant := cantC10
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC10⟩
  fits := fitsC10
  pos := posC10

theorem hC10 : nth scC10.h 0 = 0 := by decide +kernel

theorem pC100 : scC10.TieOK qC100 := PB.run_ok hC10 (List.forall_mem_nil _) rC100
theorem pC101 : scC10.TieOK qC101 := PB.run_ok hC10 (List.forall_mem_nil _) rC101
theorem pC102 : scC10.TieOK qC102 := PB.run_ok hC10 (List.forall_mem_nil _) rC102
theorem pC103 : scC10.TieOK qC103 := PB.run_ok hC10 (List.forall_mem_nil _) rC103
theorem pC104 : scC10.TieOK qC104 := PB.run_ok hC10 (List.forall_mem_nil _) rC104
theorem pC105 : scC10.TieOK qC105 := PB.run_ok hC10 (List.forall_mem_nil _) rC105
theorem pC106 : scC10.TieOK qC106 := PB.run_ok hC10 (List.forall_mem_nil _) rC106
theorem pC107 : scC10.TieOK qC107 := PB.run_ok hC10 (List.forall_mem_nil _) rC107
theorem pC108 : scC10.TieOK qC108 := PB.run_ok hC10 (List.forall_mem_nil _) rC108
theorem pC109 : scC10.TieOK qC109 := PB.run_ok hC10 (List.forall_mem_nil _) rC109
theorem pC1010 : scC10.TieOK qC1010 := PB.run_ok hC10 (List.forall_mem_nil _) rC1010
theorem pC1011 : scC10.TieOK qC1011 := PB.run_ok hC10 (List.forall_mem_nil _) rC1011
theorem pC1012 : scC10.TieOK qC1012 := PB.run_ok hC10 (List.forall_mem_nil _) rC1012
theorem pC1013 : scC10.TieOK qC1013 := PB.run_ok hC10 (List.forall_mem_nil _) rC1013
theorem pC1014 : scC10.TieOK qC1014 := PB.run_ok hC10 (List.forall_mem_nil _) rC1014
theorem pC1015 : scC10.TieOK qC1015 := PB.run_ok hC10 (List.forall_mem_cons.2 ⟨pC1014, List.forall_mem_nil _⟩) rC1015
theorem pC1016 : scC10.TieOK qC1016 := PB.run_ok hC10 (List.forall_mem_nil _) rC1016
theorem pC1017 : scC10.TieOK qC1017 := PB.run_ok hC10 (List.forall_mem_nil _) rC1017
theorem pC1018 : scC10.TieOK qC1018 := PB.run_ok hC10 (List.forall_mem_nil _) rC1018
theorem pC1019 : scC10.TieOK qC1019 := PB.run_ok hC10 (List.forall_mem_nil _) rC1019
theorem pC1020 : scC10.TieOK qC1020 := PB.run_ok hC10 (List.forall_mem_nil _) rC1020
theorem pC1021 : scC10.TieOK qC1021 := PB.run_ok hC10 (List.forall_mem_nil _) rC1021
theorem pC1022 : scC10.TieOK qC1022 := PB.run_ok hC10 (List.forall_mem_nil _) rC1022
theorem pC1023 : scC10.TieOK qC1023 := PB.run_ok hC10 (List.forall_mem_nil _) rC1023
theorem pC1024 : scC10.TieOK qC1024 := PB.run_ok hC10 (List.forall_mem_nil _) rC1024
theorem pC1025 : scC10.TieOK qC1025 := PB.run_ok hC10 (List.forall_mem_nil _) rC1025
theorem pC1026 : scC10.TieOK qC1026 := PB.run_ok hC10 (List.forall_mem_cons.2 ⟨pC1023, List.forall_mem_cons.2 ⟨pC1024, List.forall_mem_cons.2 ⟨pC1025, List.forall_mem_nil _⟩⟩⟩) rC1026
theorem pC1027 : scC10.TieOK qC1027 := PB.run_ok hC10 (List.forall_mem_nil _) rC1027
theorem pC1028 : scC10.TieOK qC1028 := PB.run_ok hC10 (List.forall_mem_nil _) rC1028
theorem pC1029 : scC10.TieOK qC1029 := PB.run_ok hC10 (List.forall_mem_nil _) rC1029
theorem pC1030 : scC10.TieOK qC1030 := PB.run_ok hC10 (List.forall_mem_nil _) rC1030
theorem pC1031 : scC10.TieOK qC1031 := PB.run_ok hC10 (List.forall_mem_nil _) rC1031
theorem pC1032 : scC10.TieOK qC1032 := PB.run_ok hC10 (List.forall_mem_nil _) rC1032
theorem pC1033 : scC10.TieOK qC1033 := PB.run_ok hC10 (List.forall_mem_nil _) rC1033
theorem pC1034 : scC10.TieOK qC1034 := PB.run_ok hC10 (List.forall_mem_nil _) rC1034
theorem pC1035 : scC10.TieOK qC1035 := PB.run_ok hC10 (List.forall_mem_nil _) rC1035
theorem pC1036 : scC10.TieOK qC1036 := PB.run_ok hC10 (List.forall_mem_nil _) rC1036
theorem pC1037 : scC10.TieOK qC1037 := PB.run_ok hC10 (List.forall_mem_nil _) rC1037
theorem pC1038 : scC10.TieOK qC1038 := PB.run_ok hC10 (List.forall_mem_nil _) rC1038
theorem pC1039 : scC10.TieOK qC1039 := PB.run_ok hC10 (List.forall_mem_nil _) rC1039
theorem pC1040 : scC10.TieOK qC1040 := PB.run_ok hC10 (List.forall_mem_nil _) rC1040
theorem pC1041 : scC10.TieOK qC1041 := PB.run_ok hC10 (List.forall_mem_nil _) rC1041
theorem pC1042 : scC10.TieOK qC1042 := PB.run_ok hC10 (List.forall_mem_nil _) rC1042
theorem pC1043 : scC10.TieOK qC1043 := PB.run_ok hC10 (List.forall_mem_nil _) rC1043
theorem pC1044 : scC10.TieOK qC1044 := PB.run_ok hC10 (List.forall_mem_nil _) rC1044
theorem pC1045 : scC10.TieOK qC1045 := PB.run_ok hC10 (List.forall_mem_nil _) rC1045
theorem pC1046 : scC10.TieOK qC1046 := PB.run_ok hC10 (List.forall_mem_nil _) rC1046
theorem pC1047 : scC10.TieOK qC1047 := PB.run_ok hC10 (List.forall_mem_nil _) rC1047
theorem pC1048 : scC10.TieOK qC1048 := PB.run_ok hC10 (List.forall_mem_nil _) rC1048
theorem pC1049 : scC10.TieOK qC1049 := PB.run_ok hC10 (List.forall_mem_nil _) rC1049
theorem pC1050 : scC10.TieOK qC1050 := PB.run_ok hC10 (List.forall_mem_nil _) rC1050
theorem pC1051 : scC10.TieOK qC1051 := PB.run_ok hC10 (List.forall_mem_nil _) rC1051
theorem pC1052 : scC10.TieOK qC1052 := PB.run_ok hC10 (List.forall_mem_nil _) rC1052
theorem pC1053 : scC10.TieOK qC1053 := PB.run_ok hC10 (List.forall_mem_nil _) rC1053
theorem pC1054 : scC10.TieOK qC1054 := PB.run_ok hC10 (List.forall_mem_nil _) rC1054
theorem pC1055 : scC10.TieOK qC1055 := PB.run_ok hC10 (List.forall_mem_nil _) rC1055
theorem pC1056 : scC10.TieOK qC1056 := PB.run_ok hC10 (List.forall_mem_nil _) rC1056
theorem pC1057 : scC10.TieOK qC1057 := PB.run_ok hC10 (List.forall_mem_nil _) rC1057
theorem pC1058 : scC10.TieOK qC1058 := PB.run_ok hC10 (List.forall_mem_nil _) rC1058
theorem pC1059 : scC10.TieOK qC1059 := PB.run_ok hC10 (List.forall_mem_nil _) rC1059
theorem pC1060 : scC10.TieOK qC1060 := PB.run_ok hC10 (List.forall_mem_nil _) rC1060
theorem pC1061 : scC10.TieOK qC1061 := PB.run_ok hC10 (List.forall_mem_nil _) rC1061
theorem pC1062 : scC10.TieOK qC1062 := PB.run_ok hC10 (List.forall_mem_nil _) rC1062
theorem pC1063 : scC10.TieOK qC1063 := PB.run_ok hC10 (List.forall_mem_nil _) rC1063
theorem pC1064 : scC10.TieOK qC1064 := PB.run_ok hC10 (List.forall_mem_nil _) rC1064
theorem pC1065 : scC10.TieOK qC1065 := PB.run_ok hC10 (List.forall_mem_nil _) rC1065
theorem pC1066 : scC10.TieOK qC1066 := PB.run_ok hC10 (List.forall_mem_nil _) rC1066
theorem pC1067 : scC10.TieOK qC1067 := PB.run_ok hC10 (List.forall_mem_nil _) rC1067
theorem pC1068 : scC10.TieOK qC1068 := PB.run_ok hC10 (List.forall_mem_nil _) rC1068
theorem pC1069 : scC10.TieOK qC1069 := PB.run_ok hC10 (List.forall_mem_nil _) rC1069
theorem pC1070 : scC10.TieOK qC1070 := PB.run_ok hC10 (List.forall_mem_nil _) rC1070
theorem pC1071 : scC10.TieOK qC1071 := PB.run_ok hC10 (List.forall_mem_nil _) rC1071
theorem pC1072 : scC10.TieOK qC1072 := PB.run_ok hC10 (List.forall_mem_nil _) rC1072
theorem pC1073 : scC10.TieOK qC1073 := PB.run_ok hC10 (List.forall_mem_nil _) rC1073
theorem pC1074 : scC10.TieOK qC1074 := PB.run_ok hC10 (List.forall_mem_nil _) rC1074
theorem pC1075 : scC10.TieOK qC1075 := PB.run_ok hC10 (List.forall_mem_nil _) rC1075
theorem pC1076 : scC10.TieOK qC1076 := PB.run_ok hC10 (List.forall_mem_nil _) rC1076
theorem pC1077 : scC10.TieOK qC1077 := PB.run_ok hC10 (List.forall_mem_nil _) rC1077
theorem pC1078 : scC10.TieOK qC1078 := PB.run_ok hC10 (List.forall_mem_nil _) rC1078
theorem pC1079 : scC10.TieOK qC1079 := PB.run_ok hC10 (List.forall_mem_nil _) rC1079
theorem pC1080 : scC10.TieOK qC1080 := PB.run_ok hC10 (List.forall_mem_nil _) rC1080
theorem pC1081 : scC10.TieOK qC1081 := PB.run_ok hC10 (List.forall_mem_nil _) rC1081
theorem pC1082 : scC10.TieOK qC1082 := PB.run_ok hC10 (List.forall_mem_nil _) rC1082
theorem pC1083 : scC10.TieOK qC1083 := PB.run_ok hC10 (List.forall_mem_nil _) rC1083
theorem pC1084 : scC10.TieOK qC1084 := PB.run_ok hC10 (List.forall_mem_nil _) rC1084
theorem pC1085 : scC10.TieOK qC1085 := PB.run_ok hC10 (List.forall_mem_nil _) rC1085
theorem pC1086 : scC10.TieOK qC1086 := PB.run_ok hC10 (List.forall_mem_nil _) rC1086
theorem pC1087 : scC10.TieOK qC1087 := PB.run_ok hC10 (List.forall_mem_nil _) rC1087
theorem pC1088 : scC10.TieOK qC1088 := PB.run_ok hC10 (List.forall_mem_nil _) rC1088
theorem pC1089 : scC10.TieOK qC1089 := PB.run_ok hC10 (List.forall_mem_nil _) rC1089
theorem pC1090 : scC10.TieOK qC1090 := PB.run_ok hC10 (List.forall_mem_nil _) rC1090
theorem pC1091 : scC10.TieOK qC1091 := PB.run_ok hC10 (List.forall_mem_nil _) rC1091
theorem pC1092 : scC10.TieOK qC1092 := PB.run_ok hC10 (List.forall_mem_nil _) rC1092
theorem pC1093 : scC10.TieOK qC1093 := PB.run_ok hC10 (List.forall_mem_nil _) rC1093
theorem pC1094 : scC10.TieOK qC1094 := PB.run_ok hC10 (List.forall_mem_nil _) rC1094
theorem pC1095 : scC10.TieOK qC1095 := PB.run_ok hC10 (List.forall_mem_nil _) rC1095
theorem pC1096 : scC10.TieOK qC1096 := PB.run_ok hC10 (List.forall_mem_nil _) rC1096
theorem pC1097 : scC10.TieOK qC1097 := PB.run_ok hC10 (List.forall_mem_nil _) rC1097
theorem pC1098 : scC10.TieOK qC1098 := PB.run_ok hC10 (List.forall_mem_nil _) rC1098
theorem pC1099 : scC10.TieOK qC1099 := PB.run_ok hC10 (List.forall_mem_cons.2 ⟨pC1098, List.forall_mem_nil _⟩) rC1099
theorem pC10100 : scC10.TieOK qC10100 := PB.run_ok hC10 (List.forall_mem_nil _) rC10100
theorem pC10101 : scC10.TieOK qC10101 := PB.run_ok hC10 (List.forall_mem_nil _) rC10101
theorem pC10102 : scC10.TieOK qC10102 := PB.run_ok hC10 (List.forall_mem_nil _) rC10102
theorem pC10103 : scC10.TieOK qC10103 := PB.run_ok hC10 (List.forall_mem_nil _) rC10103
theorem pC10104 : scC10.TieOK qC10104 := PB.run_ok hC10 (List.forall_mem_nil _) rC10104
theorem pC10105 : scC10.TieOK qC10105 := PB.run_ok hC10 (List.forall_mem_nil _) rC10105
theorem pC10106 : scC10.TieOK qC10106 := PB.run_ok hC10 (List.forall_mem_nil _) rC10106
theorem pC10107 : scC10.TieOK qC10107 := PB.run_ok hC10 (List.forall_mem_nil _) rC10107
theorem pC10108 : scC10.TieOK qC10108 := PB.run_ok hC10 (List.forall_mem_nil _) rC10108
theorem pC10109 : scC10.TieOK qC10109 := PB.run_ok hC10 (List.forall_mem_nil _) rC10109
theorem pC10110 : scC10.TieOK qC10110 := PB.run_ok hC10 (List.forall_mem_nil _) rC10110
theorem pC10111 : scC10.TieOK qC10111 := PB.run_ok hC10 (List.forall_mem_nil _) rC10111
theorem pC10112 : scC10.TieOK qC10112 := PB.run_ok hC10 (List.forall_mem_cons.2 ⟨pC10111, List.forall_mem_nil _⟩) rC10112
theorem pC10113 : scC10.TieOK qC10113 := PB.run_ok hC10 (List.forall_mem_nil _) rC10113
theorem pC10114 : scC10.TieOK qC10114 := PB.run_ok hC10 (List.forall_mem_nil _) rC10114
theorem pC10115 : scC10.TieOK qC10115 := PB.run_ok hC10 (List.forall_mem_nil _) rC10115
theorem pC10116 : scC10.TieOK qC10116 := PB.run_ok hC10 (List.forall_mem_nil _) rC10116
theorem pC10117 : scC10.TieOK qC10117 := PB.run_ok hC10 (List.forall_mem_nil _) rC10117
theorem kC100 : scC10.Cl nC100 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC100
theorem kC101 : scC10.Cl nC101 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC101
theorem kC102 : scC10.Cl nC102 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC101, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC100, List.forall_mem_nil _⟩) cC102
theorem kC103 : scC10.Cl nC103 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC102, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC101, List.forall_mem_nil _⟩) cC103
theorem kC104 : scC10.Cl nC104 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC102, List.forall_mem_cons.2 ⟨pC103, List.forall_mem_nil _⟩⟩) cC104
theorem kC105 : scC10.Cl nC105 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC104, List.forall_mem_cons.2 ⟨pC105, List.forall_mem_cons.2 ⟨pC106, List.forall_mem_cons.2 ⟨pC107, List.forall_mem_cons.2 ⟨pC108, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC105
theorem kC106 : scC10.Cl nC106 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC106
theorem kC107 : scC10.Cl nC107 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC107
theorem kC108 : scC10.Cl nC108 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC106, List.forall_mem_cons.2 ⟨kC107, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC108
theorem kC109 : scC10.Cl nC109 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC109, List.forall_mem_cons.2 ⟨pC1010, List.forall_mem_cons.2 ⟨pC1011, List.forall_mem_cons.2 ⟨pC1012, List.forall_mem_cons.2 ⟨pC1013, List.forall_mem_cons.2 ⟨pC1015, List.forall_mem_cons.2 ⟨pC1016, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC109
theorem kC1010 : scC10.Cl nC1010 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1017, List.forall_mem_cons.2 ⟨pC1018, List.forall_mem_cons.2 ⟨pC1019, List.forall_mem_cons.2 ⟨pC1020, List.forall_mem_cons.2 ⟨pC1021, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC1010
theorem kC1011 : scC10.Cl nC1011 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1022, List.forall_mem_nil _⟩) cC1011
theorem kC1012 : scC10.Cl nC1012 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1012
theorem kC1013 : scC10.Cl nC1013 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1013
theorem kC1014 : scC10.Cl nC1014 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC1012, List.forall_mem_cons.2 ⟨kC1013, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC1014
theorem kC1015 : scC10.Cl nC1015 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1015
theorem kC1016 : scC10.Cl nC1016 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1027, List.forall_mem_cons.2 ⟨pC1028, List.forall_mem_cons.2 ⟨pC1029, List.forall_mem_cons.2 ⟨pC1030, List.forall_mem_cons.2 ⟨pC1031, List.forall_mem_cons.2 ⟨pC1032, List.forall_mem_cons.2 ⟨pC1033, List.forall_mem_cons.2 ⟨pC1034, List.forall_mem_cons.2 ⟨pC1035, List.forall_mem_cons.2 ⟨pC1036, List.forall_mem_cons.2 ⟨pC1037, List.forall_mem_cons.2 ⟨pC1038, List.forall_mem_cons.2 ⟨pC1039, List.forall_mem_cons.2 ⟨pC1040, List.forall_mem_cons.2 ⟨pC1041, List.forall_mem_cons.2 ⟨pC1042, List.forall_mem_cons.2 ⟨pC1043, List.forall_mem_cons.2 ⟨pC1044, List.forall_mem_cons.2 ⟨pC1045, List.forall_mem_cons.2 ⟨pC1046, List.forall_mem_cons.2 ⟨pC1047, List.forall_mem_cons.2 ⟨pC1048, List.forall_mem_cons.2 ⟨pC1049, List.forall_mem_cons.2 ⟨pC1050, List.forall_mem_cons.2 ⟨pC1051, List.forall_mem_cons.2 ⟨pC1052, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1016
theorem kC1017 : scC10.Cl nC1017 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1017
theorem kC1018 : scC10.Cl nC1018 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC1017, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1053, List.forall_mem_cons.2 ⟨pC1054, List.forall_mem_cons.2 ⟨pC1055, List.forall_mem_cons.2 ⟨pC1056, List.forall_mem_cons.2 ⟨pC1057, List.forall_mem_cons.2 ⟨pC1058, List.forall_mem_cons.2 ⟨pC1059, List.forall_mem_cons.2 ⟨pC1060, List.forall_mem_cons.2 ⟨pC1061, List.forall_mem_cons.2 ⟨pC1062, List.forall_mem_cons.2 ⟨pC1063, List.forall_mem_cons.2 ⟨pC1064, List.forall_mem_cons.2 ⟨pC1065, List.forall_mem_cons.2 ⟨pC1066, List.forall_mem_cons.2 ⟨pC1067, List.forall_mem_cons.2 ⟨pC1068, List.forall_mem_cons.2 ⟨pC1069, List.forall_mem_cons.2 ⟨pC1070, List.forall_mem_cons.2 ⟨pC1071, List.forall_mem_cons.2 ⟨pC1072, List.forall_mem_cons.2 ⟨pC1073, List.forall_mem_cons.2 ⟨pC1074, List.forall_mem_cons.2 ⟨pC1075, List.forall_mem_cons.2 ⟨pC1076, List.forall_mem_cons.2 ⟨pC1077, List.forall_mem_cons.2 ⟨pC1078, List.forall_mem_cons.2 ⟨pC1079, List.forall_mem_cons.2 ⟨pC1080, List.forall_mem_cons.2 ⟨pC1081, List.forall_mem_cons.2 ⟨pC1082, List.forall_mem_cons.2 ⟨pC1083, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1018
theorem kC1019 : scC10.Cl nC1019 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC100, List.forall_mem_cons.2 ⟨kC103, List.forall_mem_cons.2 ⟨kC104, List.forall_mem_cons.2 ⟨kC105, List.forall_mem_cons.2 ⟨kC108, List.forall_mem_cons.2 ⟨kC109, List.forall_mem_cons.2 ⟨kC1010, List.forall_mem_cons.2 ⟨kC1011, List.forall_mem_cons.2 ⟨kC1014, List.forall_mem_cons.2 ⟨kC1015, List.forall_mem_cons.2 ⟨kC1016, List.forall_mem_cons.2 ⟨kC1018, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1026, List.forall_mem_nil _⟩) cC1019
theorem kC1020 : scC10.Cl (root true 36) := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC1019, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1020
theorem kC1021 : scC10.Cl nC1021 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1084, List.forall_mem_cons.2 ⟨pC1085, List.forall_mem_cons.2 ⟨pC1086, List.forall_mem_cons.2 ⟨pC1087, List.forall_mem_cons.2 ⟨pC1088, List.forall_mem_cons.2 ⟨pC1089, List.forall_mem_cons.2 ⟨pC1090, List.forall_mem_cons.2 ⟨pC1091, List.forall_mem_cons.2 ⟨pC1092, List.forall_mem_cons.2 ⟨pC1093, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1021
theorem kC1022 : scC10.Cl nC1022 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1094, List.forall_mem_cons.2 ⟨pC1095, List.forall_mem_cons.2 ⟨pC1096, List.forall_mem_cons.2 ⟨pC1097, List.forall_mem_cons.2 ⟨pC1099, List.forall_mem_cons.2 ⟨pC10100, List.forall_mem_cons.2 ⟨pC10101, List.forall_mem_cons.2 ⟨pC10102, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1022
theorem kC1023 : scC10.Cl nC1023 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1023
theorem kC1024 : scC10.Cl nC1024 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC1023, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC10103, List.forall_mem_cons.2 ⟨pC10104, List.forall_mem_nil _⟩⟩) cC1024
theorem kC1025 : scC10.Cl nC1025 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1025
theorem kC1026 : scC10.Cl nC1026 := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC1024, List.forall_mem_cons.2 ⟨kC1025, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC10105, List.forall_mem_cons.2 ⟨pC10106, List.forall_mem_nil _⟩⟩) cC1026
theorem kC1027 : scC10.Cl nC1027 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC10107, List.forall_mem_cons.2 ⟨pC10108, List.forall_mem_cons.2 ⟨pC10109, List.forall_mem_cons.2 ⟨pC10110, List.forall_mem_cons.2 ⟨pC10112, List.forall_mem_cons.2 ⟨pC10113, List.forall_mem_cons.2 ⟨pC10114, List.forall_mem_cons.2 ⟨pC10115, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1027
theorem kC1028 : scC10.Cl nC1028 := SB.run_ok hC10 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1028
theorem kC1029 : scC10.Cl (root false 36) := SB.run_ok hC10 (List.forall_mem_cons.2 ⟨kC1021, List.forall_mem_cons.2 ⟨kC1022, List.forall_mem_cons.2 ⟨kC1026, List.forall_mem_cons.2 ⟨kC1027, List.forall_mem_cons.2 ⟨kC1028, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC10116, List.forall_mem_cons.2 ⟨pC10117, List.forall_mem_nil _⟩⟩) cC1029

/-- **Box C10.** -/
theorem boxC10 : BoxOK 426610511577 429909046461 0 :=
  runsC10.box (C := scC10) (x := 429909046461) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC10.top 21942 36 138 = true by decide +kernel) kC1020 kC1029

end AK
