import AK.Boxes
import Cert.RC110
import Cert.RC111
import Cert.RC112
import Cert.RC113
import Cert.RC114
import Cert.RC115
import Cert.RC116
import Cert.TC111
import Cert.TC112
import Cert.TC113
import Cert.TC114

/-! # Box C11: biases from 0.3910000 to 0.3932000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC11 : RunsG tabC11 22222 bdC11 brC11 10 where
  half := halfC11
  bd := bdcC11
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC11⟩
  small := smallC11
  rows := fun k hk => by
    have hk : k < 231 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC111⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC112⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC113⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC114⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC115⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC116⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC117⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC118⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC119⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1110⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1111⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1112⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1113⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1114⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1115⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1116⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1117⟩
    rcases Nat.lt_or_ge k 180 with h | h
    · exact ⟨170, 10, by omega, by omega, rowsC1118⟩
    rcases Nat.lt_or_ge k 190 with h | h
    · exact ⟨180, 10, by omega, by omega, rowsC1119⟩
    rcases Nat.lt_or_ge k 200 with h | h
    · exact ⟨190, 10, by omega, by omega, rowsC1120⟩
    rcases Nat.lt_or_ge k 210 with h | h
    · exact ⟨200, 10, by omega, by omega, rowsC1121⟩
    rcases Nat.lt_or_ge k 220 with h | h
    · exact ⟨210, 10, by omega, by omega, rowsC1122⟩
    rcases Nat.lt_or_ge k 230 with h | h
    · exact ⟨220, 10, by omega, by omega, rowsC1123⟩
    exact ⟨230, 1, by omega, by omega, rowsC1124⟩
  len := lenC11
  cant := cantC11
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC11⟩
  fits := fitsC11
  pos := posC11

theorem hC11 : nth scC11.h 0 = 0 := by decide +kernel

theorem pC110 : scC11.TieOK qC110 := PB.run_ok hC11 (List.forall_mem_nil _) rC110
theorem pC111 : scC11.TieOK qC111 := PB.run_ok hC11 (List.forall_mem_nil _) rC111
theorem pC112 : scC11.TieOK qC112 := PB.run_ok hC11 (List.forall_mem_nil _) rC112
theorem pC113 : scC11.TieOK qC113 := PB.run_ok hC11 (List.forall_mem_nil _) rC113
theorem pC114 : scC11.TieOK qC114 := PB.run_ok hC11 (List.forall_mem_nil _) rC114
theorem pC115 : scC11.TieOK qC115 := PB.run_ok hC11 (List.forall_mem_nil _) rC115
theorem pC116 : scC11.TieOK qC116 := PB.run_ok hC11 (List.forall_mem_nil _) rC116
theorem pC117 : scC11.TieOK qC117 := PB.run_ok hC11 (List.forall_mem_nil _) rC117
theorem pC118 : scC11.TieOK qC118 := PB.run_ok hC11 (List.forall_mem_nil _) rC118
theorem pC119 : scC11.TieOK qC119 := PB.run_ok hC11 (List.forall_mem_nil _) rC119
theorem pC1110 : scC11.TieOK qC1110 := PB.run_ok hC11 (List.forall_mem_nil _) rC1110
theorem pC1111 : scC11.TieOK qC1111 := PB.run_ok hC11 (List.forall_mem_nil _) rC1111
theorem pC1112 : scC11.TieOK qC1112 := PB.run_ok hC11 (List.forall_mem_nil _) rC1112
theorem pC1113 : scC11.TieOK qC1113 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC1112, List.forall_mem_nil _⟩) rC1113
theorem pC1114 : scC11.TieOK qC1114 := PB.run_ok hC11 (List.forall_mem_nil _) rC1114
theorem pC1115 : scC11.TieOK qC1115 := PB.run_ok hC11 (List.forall_mem_nil _) rC1115
theorem pC1116 : scC11.TieOK qC1116 := PB.run_ok hC11 (List.forall_mem_nil _) rC1116
theorem pC1117 : scC11.TieOK qC1117 := PB.run_ok hC11 (List.forall_mem_nil _) rC1117
theorem pC1118 : scC11.TieOK qC1118 := PB.run_ok hC11 (List.forall_mem_nil _) rC1118
theorem pC1119 : scC11.TieOK qC1119 := PB.run_ok hC11 (List.forall_mem_nil _) rC1119
theorem pC1120 : scC11.TieOK qC1120 := PB.run_ok hC11 (List.forall_mem_nil _) rC1120
theorem pC1121 : scC11.TieOK qC1121 := PB.run_ok hC11 (List.forall_mem_nil _) rC1121
theorem pC1122 : scC11.TieOK qC1122 := PB.run_ok hC11 (List.forall_mem_nil _) rC1122
theorem pC1123 : scC11.TieOK qC1123 := PB.run_ok hC11 (List.forall_mem_nil _) rC1123
theorem pC1124 : scC11.TieOK qC1124 := PB.run_ok hC11 (List.forall_mem_nil _) rC1124
theorem pC1125 : scC11.TieOK qC1125 := PB.run_ok hC11 (List.forall_mem_nil _) rC1125
theorem pC1126 : scC11.TieOK qC1126 := PB.run_ok hC11 (List.forall_mem_nil _) rC1126
theorem pC1127 : scC11.TieOK qC1127 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC1126, List.forall_mem_nil _⟩) rC1127
theorem pC1128 : scC11.TieOK qC1128 := PB.run_ok hC11 (List.forall_mem_nil _) rC1128
theorem pC1129 : scC11.TieOK qC1129 := PB.run_ok hC11 (List.forall_mem_nil _) rC1129
theorem pC1130 : scC11.TieOK qC1130 := PB.run_ok hC11 (List.forall_mem_nil _) rC1130
theorem pC1131 : scC11.TieOK qC1131 := PB.run_ok hC11 (List.forall_mem_nil _) rC1131
theorem pC1132 : scC11.TieOK qC1132 := PB.run_ok hC11 (List.forall_mem_nil _) rC1132
theorem pC1133 : scC11.TieOK qC1133 := PB.run_ok hC11 (List.forall_mem_nil _) rC1133
theorem pC1134 : scC11.TieOK qC1134 := PB.run_ok hC11 (List.forall_mem_nil _) rC1134
theorem pC1135 : scC11.TieOK qC1135 := PB.run_ok hC11 (List.forall_mem_nil _) rC1135
theorem pC1136 : scC11.TieOK qC1136 := PB.run_ok hC11 (List.forall_mem_nil _) rC1136
theorem pC1137 : scC11.TieOK qC1137 := PB.run_ok hC11 (List.forall_mem_nil _) rC1137
theorem pC1138 : scC11.TieOK qC1138 := PB.run_ok hC11 (List.forall_mem_nil _) rC1138
theorem pC1139 : scC11.TieOK qC1139 := PB.run_ok hC11 (List.forall_mem_nil _) rC1139
theorem pC1140 : scC11.TieOK qC1140 := PB.run_ok hC11 (List.forall_mem_nil _) rC1140
theorem pC1141 : scC11.TieOK qC1141 := PB.run_ok hC11 (List.forall_mem_nil _) rC1141
theorem pC1142 : scC11.TieOK qC1142 := PB.run_ok hC11 (List.forall_mem_nil _) rC1142
theorem pC1143 : scC11.TieOK qC1143 := PB.run_ok hC11 (List.forall_mem_nil _) rC1143
theorem pC1144 : scC11.TieOK qC1144 := PB.run_ok hC11 (List.forall_mem_nil _) rC1144
theorem pC1145 : scC11.TieOK qC1145 := PB.run_ok hC11 (List.forall_mem_nil _) rC1145
theorem pC1146 : scC11.TieOK qC1146 := PB.run_ok hC11 (List.forall_mem_nil _) rC1146
theorem pC1147 : scC11.TieOK qC1147 := PB.run_ok hC11 (List.forall_mem_nil _) rC1147
theorem pC1148 : scC11.TieOK qC1148 := PB.run_ok hC11 (List.forall_mem_nil _) rC1148
theorem pC1149 : scC11.TieOK qC1149 := PB.run_ok hC11 (List.forall_mem_nil _) rC1149
theorem pC1150 : scC11.TieOK qC1150 := PB.run_ok hC11 (List.forall_mem_nil _) rC1150
theorem pC1151 : scC11.TieOK qC1151 := PB.run_ok hC11 (List.forall_mem_nil _) rC1151
theorem pC1152 : scC11.TieOK qC1152 := PB.run_ok hC11 (List.forall_mem_nil _) rC1152
theorem pC1153 : scC11.TieOK qC1153 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC1138, List.forall_mem_cons.2 ⟨pC1139, List.forall_mem_cons.2 ⟨pC1140, List.forall_mem_cons.2 ⟨pC1141, List.forall_mem_cons.2 ⟨pC1142, List.forall_mem_cons.2 ⟨pC1143, List.forall_mem_cons.2 ⟨pC1144, List.forall_mem_cons.2 ⟨pC1145, List.forall_mem_cons.2 ⟨pC1146, List.forall_mem_cons.2 ⟨pC1147, List.forall_mem_cons.2 ⟨pC1148, List.forall_mem_cons.2 ⟨pC1149, List.forall_mem_cons.2 ⟨pC1150, List.forall_mem_cons.2 ⟨pC1151, List.forall_mem_cons.2 ⟨pC1152, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) rC1153
theorem pC1154 : scC11.TieOK qC1154 := PB.run_ok hC11 (List.forall_mem_nil _) rC1154
theorem pC1155 : scC11.TieOK qC1155 := PB.run_ok hC11 (List.forall_mem_nil _) rC1155
theorem pC1156 : scC11.TieOK qC1156 := PB.run_ok hC11 (List.forall_mem_nil _) rC1156
theorem pC1157 : scC11.TieOK qC1157 := PB.run_ok hC11 (List.forall_mem_nil _) rC1157
theorem pC1158 : scC11.TieOK qC1158 := PB.run_ok hC11 (List.forall_mem_nil _) rC1158
theorem pC1159 : scC11.TieOK qC1159 := PB.run_ok hC11 (List.forall_mem_nil _) rC1159
theorem pC1160 : scC11.TieOK qC1160 := PB.run_ok hC11 (List.forall_mem_nil _) rC1160
theorem pC1161 : scC11.TieOK qC1161 := PB.run_ok hC11 (List.forall_mem_nil _) rC1161
theorem pC1162 : scC11.TieOK qC1162 := PB.run_ok hC11 (List.forall_mem_nil _) rC1162
theorem pC1163 : scC11.TieOK qC1163 := PB.run_ok hC11 (List.forall_mem_nil _) rC1163
theorem pC1164 : scC11.TieOK qC1164 := PB.run_ok hC11 (List.forall_mem_nil _) rC1164
theorem pC1165 : scC11.TieOK qC1165 := PB.run_ok hC11 (List.forall_mem_nil _) rC1165
theorem pC1166 : scC11.TieOK qC1166 := PB.run_ok hC11 (List.forall_mem_nil _) rC1166
theorem pC1167 : scC11.TieOK qC1167 := PB.run_ok hC11 (List.forall_mem_nil _) rC1167
theorem pC1168 : scC11.TieOK qC1168 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC1154, List.forall_mem_cons.2 ⟨pC1155, List.forall_mem_cons.2 ⟨pC1156, List.forall_mem_cons.2 ⟨pC1157, List.forall_mem_cons.2 ⟨pC1158, List.forall_mem_cons.2 ⟨pC1159, List.forall_mem_cons.2 ⟨pC1160, List.forall_mem_cons.2 ⟨pC1161, List.forall_mem_cons.2 ⟨pC1162, List.forall_mem_cons.2 ⟨pC1163, List.forall_mem_cons.2 ⟨pC1164, List.forall_mem_cons.2 ⟨pC1165, List.forall_mem_cons.2 ⟨pC1166, List.forall_mem_cons.2 ⟨pC1167, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) rC1168
theorem pC1169 : scC11.TieOK qC1169 := PB.run_ok hC11 (List.forall_mem_nil _) rC1169
theorem pC1170 : scC11.TieOK qC1170 := PB.run_ok hC11 (List.forall_mem_nil _) rC1170
theorem pC1171 : scC11.TieOK qC1171 := PB.run_ok hC11 (List.forall_mem_nil _) rC1171
theorem pC1172 : scC11.TieOK qC1172 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC1169, List.forall_mem_cons.2 ⟨pC1170, List.forall_mem_cons.2 ⟨pC1171, List.forall_mem_nil _⟩⟩⟩) rC1172
theorem pC1173 : scC11.TieOK qC1173 := PB.run_ok hC11 (List.forall_mem_nil _) rC1173
theorem pC1174 : scC11.TieOK qC1174 := PB.run_ok hC11 (List.forall_mem_nil _) rC1174
theorem pC1175 : scC11.TieOK qC1175 := PB.run_ok hC11 (List.forall_mem_nil _) rC1175
theorem pC1176 : scC11.TieOK qC1176 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC1173, List.forall_mem_cons.2 ⟨pC1174, List.forall_mem_cons.2 ⟨pC1175, List.forall_mem_nil _⟩⟩⟩) rC1176
theorem pC1177 : scC11.TieOK qC1177 := PB.run_ok hC11 (List.forall_mem_nil _) rC1177
theorem pC1178 : scC11.TieOK qC1178 := PB.run_ok hC11 (List.forall_mem_nil _) rC1178
theorem pC1179 : scC11.TieOK qC1179 := PB.run_ok hC11 (List.forall_mem_nil _) rC1179
theorem pC1180 : scC11.TieOK qC1180 := PB.run_ok hC11 (List.forall_mem_nil _) rC1180
theorem pC1181 : scC11.TieOK qC1181 := PB.run_ok hC11 (List.forall_mem_nil _) rC1181
theorem pC1182 : scC11.TieOK qC1182 := PB.run_ok hC11 (List.forall_mem_nil _) rC1182
theorem pC1183 : scC11.TieOK qC1183 := PB.run_ok hC11 (List.forall_mem_nil _) rC1183
theorem pC1184 : scC11.TieOK qC1184 := PB.run_ok hC11 (List.forall_mem_nil _) rC1184
theorem pC1185 : scC11.TieOK qC1185 := PB.run_ok hC11 (List.forall_mem_nil _) rC1185
theorem pC1186 : scC11.TieOK qC1186 := PB.run_ok hC11 (List.forall_mem_nil _) rC1186
theorem pC1187 : scC11.TieOK qC1187 := PB.run_ok hC11 (List.forall_mem_nil _) rC1187
theorem pC1188 : scC11.TieOK qC1188 := PB.run_ok hC11 (List.forall_mem_nil _) rC1188
theorem pC1189 : scC11.TieOK qC1189 := PB.run_ok hC11 (List.forall_mem_nil _) rC1189
theorem pC1190 : scC11.TieOK qC1190 := PB.run_ok hC11 (List.forall_mem_nil _) rC1190
theorem pC1191 : scC11.TieOK qC1191 := PB.run_ok hC11 (List.forall_mem_nil _) rC1191
theorem pC1192 : scC11.TieOK qC1192 := PB.run_ok hC11 (List.forall_mem_nil _) rC1192
theorem pC1193 : scC11.TieOK qC1193 := PB.run_ok hC11 (List.forall_mem_nil _) rC1193
theorem pC1194 : scC11.TieOK qC1194 := PB.run_ok hC11 (List.forall_mem_nil _) rC1194
theorem pC1195 : scC11.TieOK qC1195 := PB.run_ok hC11 (List.forall_mem_nil _) rC1195
theorem pC1196 : scC11.TieOK qC1196 := PB.run_ok hC11 (List.forall_mem_nil _) rC1196
theorem pC1197 : scC11.TieOK qC1197 := PB.run_ok hC11 (List.forall_mem_nil _) rC1197
theorem pC1198 : scC11.TieOK qC1198 := PB.run_ok hC11 (List.forall_mem_nil _) rC1198
theorem pC1199 : scC11.TieOK qC1199 := PB.run_ok hC11 (List.forall_mem_nil _) rC1199
theorem pC11100 : scC11.TieOK qC11100 := PB.run_ok hC11 (List.forall_mem_nil _) rC11100
theorem pC11101 : scC11.TieOK qC11101 := PB.run_ok hC11 (List.forall_mem_nil _) rC11101
theorem pC11102 : scC11.TieOK qC11102 := PB.run_ok hC11 (List.forall_mem_nil _) rC11102
theorem pC11103 : scC11.TieOK qC11103 := PB.run_ok hC11 (List.forall_mem_nil _) rC11103
theorem pC11104 : scC11.TieOK qC11104 := PB.run_ok hC11 (List.forall_mem_nil _) rC11104
theorem pC11105 : scC11.TieOK qC11105 := PB.run_ok hC11 (List.forall_mem_nil _) rC11105
theorem pC11106 : scC11.TieOK qC11106 := PB.run_ok hC11 (List.forall_mem_nil _) rC11106
theorem pC11107 : scC11.TieOK qC11107 := PB.run_ok hC11 (List.forall_mem_nil _) rC11107
theorem pC11108 : scC11.TieOK qC11108 := PB.run_ok hC11 (List.forall_mem_nil _) rC11108
theorem pC11109 : scC11.TieOK qC11109 := PB.run_ok hC11 (List.forall_mem_nil _) rC11109
theorem pC11110 : scC11.TieOK qC11110 := PB.run_ok hC11 (List.forall_mem_nil _) rC11110
theorem pC11111 : scC11.TieOK qC11111 := PB.run_ok hC11 (List.forall_mem_nil _) rC11111
theorem pC11112 : scC11.TieOK qC11112 := PB.run_ok hC11 (List.forall_mem_nil _) rC11112
theorem pC11113 : scC11.TieOK qC11113 := PB.run_ok hC11 (List.forall_mem_nil _) rC11113
theorem pC11114 : scC11.TieOK qC11114 := PB.run_ok hC11 (List.forall_mem_nil _) rC11114
theorem pC11115 : scC11.TieOK qC11115 := PB.run_ok hC11 (List.forall_mem_nil _) rC11115
theorem pC11116 : scC11.TieOK qC11116 := PB.run_ok hC11 (List.forall_mem_nil _) rC11116
theorem pC11117 : scC11.TieOK qC11117 := PB.run_ok hC11 (List.forall_mem_nil _) rC11117
theorem pC11118 : scC11.TieOK qC11118 := PB.run_ok hC11 (List.forall_mem_nil _) rC11118
theorem pC11119 : scC11.TieOK qC11119 := PB.run_ok hC11 (List.forall_mem_nil _) rC11119
theorem pC11120 : scC11.TieOK qC11120 := PB.run_ok hC11 (List.forall_mem_nil _) rC11120
theorem pC11121 : scC11.TieOK qC11121 := PB.run_ok hC11 (List.forall_mem_nil _) rC11121
theorem pC11122 : scC11.TieOK qC11122 := PB.run_ok hC11 (List.forall_mem_nil _) rC11122
theorem pC11123 : scC11.TieOK qC11123 := PB.run_ok hC11 (List.forall_mem_nil _) rC11123
theorem pC11124 : scC11.TieOK qC11124 := PB.run_ok hC11 (List.forall_mem_nil _) rC11124
theorem pC11125 : scC11.TieOK qC11125 := PB.run_ok hC11 (List.forall_mem_nil _) rC11125
theorem pC11126 : scC11.TieOK qC11126 := PB.run_ok hC11 (List.forall_mem_nil _) rC11126
theorem pC11127 : scC11.TieOK qC11127 := PB.run_ok hC11 (List.forall_mem_nil _) rC11127
theorem pC11128 : scC11.TieOK qC11128 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC11127, List.forall_mem_nil _⟩) rC11128
theorem pC11129 : scC11.TieOK qC11129 := PB.run_ok hC11 (List.forall_mem_nil _) rC11129
theorem pC11130 : scC11.TieOK qC11130 := PB.run_ok hC11 (List.forall_mem_nil _) rC11130
theorem pC11131 : scC11.TieOK qC11131 := PB.run_ok hC11 (List.forall_mem_nil _) rC11131
theorem pC11132 : scC11.TieOK qC11132 := PB.run_ok hC11 (List.forall_mem_nil _) rC11132
theorem pC11133 : scC11.TieOK qC11133 := PB.run_ok hC11 (List.forall_mem_nil _) rC11133
theorem pC11134 : scC11.TieOK qC11134 := PB.run_ok hC11 (List.forall_mem_nil _) rC11134
theorem pC11135 : scC11.TieOK qC11135 := PB.run_ok hC11 (List.forall_mem_nil _) rC11135
theorem pC11136 : scC11.TieOK qC11136 := PB.run_ok hC11 (List.forall_mem_nil _) rC11136
theorem pC11137 : scC11.TieOK qC11137 := PB.run_ok hC11 (List.forall_mem_nil _) rC11137
theorem pC11138 : scC11.TieOK qC11138 := PB.run_ok hC11 (List.forall_mem_nil _) rC11138
theorem pC11139 : scC11.TieOK qC11139 := PB.run_ok hC11 (List.forall_mem_cons.2 ⟨pC11138, List.forall_mem_nil _⟩) rC11139
theorem pC11140 : scC11.TieOK qC11140 := PB.run_ok hC11 (List.forall_mem_nil _) rC11140
theorem pC11141 : scC11.TieOK qC11141 := PB.run_ok hC11 (List.forall_mem_nil _) rC11141
theorem pC11142 : scC11.TieOK qC11142 := PB.run_ok hC11 (List.forall_mem_nil _) rC11142
theorem pC11143 : scC11.TieOK qC11143 := PB.run_ok hC11 (List.forall_mem_nil _) rC11143
theorem pC11144 : scC11.TieOK qC11144 := PB.run_ok hC11 (List.forall_mem_nil _) rC11144
theorem kC110 : scC11.Cl nC110 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_nil _) cC110
theorem kC111 : scC11.Cl nC111 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_nil _) cC111
theorem kC112 : scC11.Cl nC112 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC111, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC112
theorem kC113 : scC11.Cl nC113 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC112, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC110, List.forall_mem_nil _⟩) cC113
theorem kC114 : scC11.Cl nC114 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC111, List.forall_mem_cons.2 ⟨pC112, List.forall_mem_cons.2 ⟨pC113, List.forall_mem_cons.2 ⟨pC114, List.forall_mem_nil _⟩⟩⟩⟩) cC114
theorem kC115 : scC11.Cl nC115 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC115, List.forall_mem_cons.2 ⟨pC116, List.forall_mem_cons.2 ⟨pC117, List.forall_mem_cons.2 ⟨pC118, List.forall_mem_cons.2 ⟨pC119, List.forall_mem_cons.2 ⟨pC1110, List.forall_mem_cons.2 ⟨pC1111, List.forall_mem_cons.2 ⟨pC1113, List.forall_mem_cons.2 ⟨pC1114, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC115
theorem kC116 : scC11.Cl nC116 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_nil _) cC116
theorem kC117 : scC11.Cl nC117 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_nil _) cC117
theorem kC118 : scC11.Cl nC118 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC116, List.forall_mem_cons.2 ⟨kC117, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC118
theorem kC119 : scC11.Cl nC119 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC110, List.forall_mem_cons.2 ⟨kC113, List.forall_mem_cons.2 ⟨kC114, List.forall_mem_cons.2 ⟨kC115, List.forall_mem_cons.2 ⟨kC118, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC119
theorem kC1110 : scC11.Cl nC1110 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1115, List.forall_mem_cons.2 ⟨pC1116, List.forall_mem_cons.2 ⟨pC1117, List.forall_mem_cons.2 ⟨pC1118, List.forall_mem_nil _⟩⟩⟩⟩) cC1110
theorem kC1111 : scC11.Cl nC1111 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1119, List.forall_mem_cons.2 ⟨pC1120, List.forall_mem_cons.2 ⟨pC1121, List.forall_mem_cons.2 ⟨pC1122, List.forall_mem_cons.2 ⟨pC1123, List.forall_mem_cons.2 ⟨pC1124, List.forall_mem_cons.2 ⟨pC1125, List.forall_mem_cons.2 ⟨pC1127, List.forall_mem_cons.2 ⟨pC1128, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1111
theorem kC1112 : scC11.Cl nC1112 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1129, List.forall_mem_cons.2 ⟨pC1130, List.forall_mem_cons.2 ⟨pC1131, List.forall_mem_cons.2 ⟨pC1132, List.forall_mem_cons.2 ⟨pC1133, List.forall_mem_cons.2 ⟨pC1134, List.forall_mem_cons.2 ⟨pC1135, List.forall_mem_cons.2 ⟨pC1136, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1112
theorem kC1113 : scC11.Cl nC1113 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1113
theorem kC1114 : scC11.Cl nC1114 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC1113, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1114
theorem kC1115 : scC11.Cl nC1115 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC1110, List.forall_mem_cons.2 ⟨kC1111, List.forall_mem_cons.2 ⟨kC1112, List.forall_mem_cons.2 ⟨kC1114, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1137, List.forall_mem_cons.2 ⟨pC1153, List.forall_mem_cons.2 ⟨pC1168, List.forall_mem_cons.2 ⟨pC1172, List.forall_mem_cons.2 ⟨pC1176, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC1115
theorem kC1116 : scC11.Cl nC1116 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1116
theorem kC1117 : scC11.Cl nC1117 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1177, List.forall_mem_cons.2 ⟨pC1178, List.forall_mem_cons.2 ⟨pC1179, List.forall_mem_cons.2 ⟨pC1180, List.forall_mem_cons.2 ⟨pC1181, List.forall_mem_cons.2 ⟨pC1182, List.forall_mem_cons.2 ⟨pC1183, List.forall_mem_cons.2 ⟨pC1184, List.forall_mem_cons.2 ⟨pC1185, List.forall_mem_cons.2 ⟨pC1186, List.forall_mem_cons.2 ⟨pC1187, List.forall_mem_cons.2 ⟨pC1188, List.forall_mem_cons.2 ⟨pC1189, List.forall_mem_cons.2 ⟨pC1190, List.forall_mem_cons.2 ⟨pC1191, List.forall_mem_cons.2 ⟨pC1192, List.forall_mem_cons.2 ⟨pC1193, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1117
theorem kC1118 : scC11.Cl nC1118 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1194, List.forall_mem_cons.2 ⟨pC1195, List.forall_mem_cons.2 ⟨pC1196, List.forall_mem_cons.2 ⟨pC1197, List.forall_mem_cons.2 ⟨pC1198, List.forall_mem_cons.2 ⟨pC1199, List.forall_mem_cons.2 ⟨pC11100, List.forall_mem_cons.2 ⟨pC11101, List.forall_mem_cons.2 ⟨pC11102, List.forall_mem_cons.2 ⟨pC11103, List.forall_mem_cons.2 ⟨pC11104, List.forall_mem_cons.2 ⟨pC11105, List.forall_mem_cons.2 ⟨pC11106, List.forall_mem_cons.2 ⟨pC11107, List.forall_mem_cons.2 ⟨pC11108, List.forall_mem_cons.2 ⟨pC11109, List.forall_mem_cons.2 ⟨pC11110, List.forall_mem_cons.2 ⟨pC11111, List.forall_mem_cons.2 ⟨pC11112, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1118
theorem kC1119 : scC11.Cl (root true 36) := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC119, List.forall_mem_cons.2 ⟨kC1115, List.forall_mem_cons.2 ⟨kC1116, List.forall_mem_cons.2 ⟨kC1117, List.forall_mem_cons.2 ⟨kC1118, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC1119
theorem kC1120 : scC11.Cl nC1120 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC11113, List.forall_mem_cons.2 ⟨pC11114, List.forall_mem_cons.2 ⟨pC11115, List.forall_mem_cons.2 ⟨pC11116, List.forall_mem_cons.2 ⟨pC11117, List.forall_mem_cons.2 ⟨pC11118, List.forall_mem_cons.2 ⟨pC11119, List.forall_mem_cons.2 ⟨pC11120, List.forall_mem_cons.2 ⟨pC11121, List.forall_mem_cons.2 ⟨pC11122, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1120
theorem kC1121 : scC11.Cl nC1121 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC11132, List.forall_mem_nil _⟩) cC1121
theorem kC1122 : scC11.Cl nC1122 := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC1120, List.forall_mem_cons.2 ⟨kC1121, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC11123, List.forall_mem_cons.2 ⟨pC11124, List.forall_mem_cons.2 ⟨pC11125, List.forall_mem_cons.2 ⟨pC11126, List.forall_mem_cons.2 ⟨pC11128, List.forall_mem_cons.2 ⟨pC11129, List.forall_mem_cons.2 ⟨pC11130, List.forall_mem_cons.2 ⟨pC11131, List.forall_mem_cons.2 ⟨pC11133, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1122
theorem kC1123 : scC11.Cl nC1123 := SB.run_ok hC11 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC11134, List.forall_mem_cons.2 ⟨pC11135, List.forall_mem_cons.2 ⟨pC11136, List.forall_mem_cons.2 ⟨pC11137, List.forall_mem_cons.2 ⟨pC11139, List.forall_mem_cons.2 ⟨pC11140, List.forall_mem_cons.2 ⟨pC11141, List.forall_mem_cons.2 ⟨pC11142, List.forall_mem_cons.2 ⟨pC11143, List.forall_mem_cons.2 ⟨pC11144, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1123
theorem kC1124 : scC11.Cl (root false 36) := SB.run_ok hC11 (List.forall_mem_cons.2 ⟨kC1122, List.forall_mem_cons.2 ⟨kC1123, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC1124

/-- **Box C11.** -/
theorem boxC11 : BoxOK 429909046460 432327972042 0 :=
  runsC11.box (C := scC11) (x := 432327972042) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC11.top 22222 36 184 = true by decide +kernel) kC1119 kC1124

end AK
