import AK.Boxes
import Cert.RC120
import Cert.RC121
import Cert.RC122
import Cert.RC123
import Cert.RC124
import Cert.RC125
import Cert.RC126
import Cert.TC121
import Cert.TC122
import Cert.TC123
import Cert.TC124
import Cert.TC125
import Cert.TC126
import Cert.TC127
import Cert.TC128
import Cert.TC129

/-! # Box C12: biases from 0.3932000 to 0.3952634, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC12 : RunsG tabC12 22428 bdC12 brC12 10 where
  half := halfC12
  bd := bdcC12
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC12⟩
  small := smallC12
  rows := fun k hk => by
    have hk : k < 231 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC121⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC122⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC123⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC124⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC125⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC126⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC127⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC128⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC129⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1210⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1211⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1212⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1213⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1214⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1215⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1216⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1217⟩
    rcases Nat.lt_or_ge k 180 with h | h
    · exact ⟨170, 10, by omega, by omega, rowsC1218⟩
    rcases Nat.lt_or_ge k 190 with h | h
    · exact ⟨180, 10, by omega, by omega, rowsC1219⟩
    rcases Nat.lt_or_ge k 200 with h | h
    · exact ⟨190, 10, by omega, by omega, rowsC1220⟩
    rcases Nat.lt_or_ge k 210 with h | h
    · exact ⟨200, 10, by omega, by omega, rowsC1221⟩
    rcases Nat.lt_or_ge k 220 with h | h
    · exact ⟨210, 10, by omega, by omega, rowsC1222⟩
    rcases Nat.lt_or_ge k 230 with h | h
    · exact ⟨220, 10, by omega, by omega, rowsC1223⟩
    exact ⟨230, 1, by omega, by omega, rowsC1224⟩
  len := lenC12
  cant := cantC12
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC12⟩
  fits := fitsC12
  pos := posC12

theorem hC12 : nth scC12.h 0 = 0 := by decide +kernel

theorem pC120 : scC12.TieOK qC120 := PB.run_ok hC12 (List.forall_mem_nil _) rC120
theorem pC121 : scC12.TieOK qC121 := PB.run_ok hC12 (List.forall_mem_nil _) rC121
theorem pC122 : scC12.TieOK qC122 := PB.run_ok hC12 (List.forall_mem_nil _) rC122
theorem pC123 : scC12.TieOK qC123 := PB.run_ok hC12 (List.forall_mem_nil _) rC123
theorem pC124 : scC12.TieOK qC124 := PB.run_ok hC12 (List.forall_mem_nil _) rC124
theorem pC125 : scC12.TieOK qC125 := PB.run_ok hC12 (List.forall_mem_nil _) rC125
theorem pC126 : scC12.TieOK qC126 := PB.run_ok hC12 (List.forall_mem_nil _) rC126
theorem pC127 : scC12.TieOK qC127 := PB.run_ok hC12 (List.forall_mem_nil _) rC127
theorem pC128 : scC12.TieOK qC128 := PB.run_ok hC12 (List.forall_mem_nil _) rC128
theorem pC129 : scC12.TieOK qC129 := PB.run_ok hC12 (List.forall_mem_nil _) rC129
theorem pC1210 : scC12.TieOK qC1210 := PB.run_ok hC12 (List.forall_mem_nil _) rC1210
theorem pC1211 : scC12.TieOK qC1211 := PB.run_ok hC12 (List.forall_mem_nil _) rC1211
theorem pC1212 : scC12.TieOK qC1212 := PB.run_ok hC12 (List.forall_mem_nil _) rC1212
theorem pC1213 : scC12.TieOK qC1213 := PB.run_ok hC12 (List.forall_mem_nil _) rC1213
theorem pC1214 : scC12.TieOK qC1214 := PB.run_ok hC12 (List.forall_mem_cons.2 ⟨pC1213, List.forall_mem_nil _⟩) rC1214
theorem pC1215 : scC12.TieOK qC1215 := PB.run_ok hC12 (List.forall_mem_nil _) rC1215
theorem pC1216 : scC12.TieOK qC1216 := PB.run_ok hC12 (List.forall_mem_nil _) rC1216
theorem pC1217 : scC12.TieOK qC1217 := PB.run_ok hC12 (List.forall_mem_nil _) rC1217
theorem pC1218 : scC12.TieOK qC1218 := PB.run_ok hC12 (List.forall_mem_nil _) rC1218
theorem pC1219 : scC12.TieOK qC1219 := PB.run_ok hC12 (List.forall_mem_nil _) rC1219
theorem pC1220 : scC12.TieOK qC1220 := PB.run_ok hC12 (List.forall_mem_nil _) rC1220
theorem pC1221 : scC12.TieOK qC1221 := PB.run_ok hC12 (List.forall_mem_nil _) rC1221
theorem pC1222 : scC12.TieOK qC1222 := PB.run_ok hC12 (List.forall_mem_nil _) rC1222
theorem pC1223 : scC12.TieOK qC1223 := PB.run_ok hC12 (List.forall_mem_nil _) rC1223
theorem pC1224 : scC12.TieOK qC1224 := PB.run_ok hC12 (List.forall_mem_nil _) rC1224
theorem pC1225 : scC12.TieOK qC1225 := PB.run_ok hC12 (List.forall_mem_nil _) rC1225
theorem pC1226 : scC12.TieOK qC1226 := PB.run_ok hC12 (List.forall_mem_nil _) rC1226
theorem pC1227 : scC12.TieOK qC1227 := PB.run_ok hC12 (List.forall_mem_nil _) rC1227
theorem pC1228 : scC12.TieOK qC1228 := PB.run_ok hC12 (List.forall_mem_nil _) rC1228
theorem pC1229 : scC12.TieOK qC1229 := PB.run_ok hC12 (List.forall_mem_nil _) rC1229
theorem pC1230 : scC12.TieOK qC1230 := PB.run_ok hC12 (List.forall_mem_nil _) rC1230
theorem pC1231 : scC12.TieOK qC1231 := PB.run_ok hC12 (List.forall_mem_nil _) rC1231
theorem pC1232 : scC12.TieOK qC1232 := PB.run_ok hC12 (List.forall_mem_nil _) rC1232
theorem pC1233 : scC12.TieOK qC1233 := PB.run_ok hC12 (List.forall_mem_nil _) rC1233
theorem pC1234 : scC12.TieOK qC1234 := PB.run_ok hC12 (List.forall_mem_nil _) rC1234
theorem pC1235 : scC12.TieOK qC1235 := PB.run_ok hC12 (List.forall_mem_nil _) rC1235
theorem pC1236 : scC12.TieOK qC1236 := PB.run_ok hC12 (List.forall_mem_nil _) rC1236
theorem pC1237 : scC12.TieOK qC1237 := PB.run_ok hC12 (List.forall_mem_cons.2 ⟨pC1234, List.forall_mem_cons.2 ⟨pC1235, List.forall_mem_cons.2 ⟨pC1236, List.forall_mem_nil _⟩⟩⟩) rC1237
theorem pC1238 : scC12.TieOK qC1238 := PB.run_ok hC12 (List.forall_mem_nil _) rC1238
theorem pC1239 : scC12.TieOK qC1239 := PB.run_ok hC12 (List.forall_mem_nil _) rC1239
theorem pC1240 : scC12.TieOK qC1240 := PB.run_ok hC12 (List.forall_mem_nil _) rC1240
theorem pC1241 : scC12.TieOK qC1241 := PB.run_ok hC12 (List.forall_mem_nil _) rC1241
theorem pC1242 : scC12.TieOK qC1242 := PB.run_ok hC12 (List.forall_mem_nil _) rC1242
theorem pC1243 : scC12.TieOK qC1243 := PB.run_ok hC12 (List.forall_mem_nil _) rC1243
theorem pC1244 : scC12.TieOK qC1244 := PB.run_ok hC12 (List.forall_mem_nil _) rC1244
theorem pC1245 : scC12.TieOK qC1245 := PB.run_ok hC12 (List.forall_mem_nil _) rC1245
theorem pC1246 : scC12.TieOK qC1246 := PB.run_ok hC12 (List.forall_mem_nil _) rC1246
theorem pC1247 : scC12.TieOK qC1247 := PB.run_ok hC12 (List.forall_mem_nil _) rC1247
theorem pC1248 : scC12.TieOK qC1248 := PB.run_ok hC12 (List.forall_mem_nil _) rC1248
theorem pC1249 : scC12.TieOK qC1249 := PB.run_ok hC12 (List.forall_mem_nil _) rC1249
theorem pC1250 : scC12.TieOK qC1250 := PB.run_ok hC12 (List.forall_mem_nil _) rC1250
theorem pC1251 : scC12.TieOK qC1251 := PB.run_ok hC12 (List.forall_mem_nil _) rC1251
theorem pC1252 : scC12.TieOK qC1252 := PB.run_ok hC12 (List.forall_mem_nil _) rC1252
theorem pC1253 : scC12.TieOK qC1253 := PB.run_ok hC12 (List.forall_mem_nil _) rC1253
theorem pC1254 : scC12.TieOK qC1254 := PB.run_ok hC12 (List.forall_mem_nil _) rC1254
theorem pC1255 : scC12.TieOK qC1255 := PB.run_ok hC12 (List.forall_mem_nil _) rC1255
theorem pC1256 : scC12.TieOK qC1256 := PB.run_ok hC12 (List.forall_mem_nil _) rC1256
theorem pC1257 : scC12.TieOK qC1257 := PB.run_ok hC12 (List.forall_mem_nil _) rC1257
theorem pC1258 : scC12.TieOK qC1258 := PB.run_ok hC12 (List.forall_mem_nil _) rC1258
theorem pC1259 : scC12.TieOK qC1259 := PB.run_ok hC12 (List.forall_mem_nil _) rC1259
theorem pC1260 : scC12.TieOK qC1260 := PB.run_ok hC12 (List.forall_mem_nil _) rC1260
theorem pC1261 : scC12.TieOK qC1261 := PB.run_ok hC12 (List.forall_mem_nil _) rC1261
theorem pC1262 : scC12.TieOK qC1262 := PB.run_ok hC12 (List.forall_mem_nil _) rC1262
theorem pC1263 : scC12.TieOK qC1263 := PB.run_ok hC12 (List.forall_mem_nil _) rC1263
theorem pC1264 : scC12.TieOK qC1264 := PB.run_ok hC12 (List.forall_mem_nil _) rC1264
theorem pC1265 : scC12.TieOK qC1265 := PB.run_ok hC12 (List.forall_mem_nil _) rC1265
theorem pC1266 : scC12.TieOK qC1266 := PB.run_ok hC12 (List.forall_mem_nil _) rC1266
theorem pC1267 : scC12.TieOK qC1267 := PB.run_ok hC12 (List.forall_mem_nil _) rC1267
theorem pC1268 : scC12.TieOK qC1268 := PB.run_ok hC12 (List.forall_mem_nil _) rC1268
theorem pC1269 : scC12.TieOK qC1269 := PB.run_ok hC12 (List.forall_mem_nil _) rC1269
theorem pC1270 : scC12.TieOK qC1270 := PB.run_ok hC12 (List.forall_mem_nil _) rC1270
theorem pC1271 : scC12.TieOK qC1271 := PB.run_ok hC12 (List.forall_mem_nil _) rC1271
theorem pC1272 : scC12.TieOK qC1272 := PB.run_ok hC12 (List.forall_mem_nil _) rC1272
theorem pC1273 : scC12.TieOK qC1273 := PB.run_ok hC12 (List.forall_mem_nil _) rC1273
theorem pC1274 : scC12.TieOK qC1274 := PB.run_ok hC12 (List.forall_mem_nil _) rC1274
theorem pC1275 : scC12.TieOK qC1275 := PB.run_ok hC12 (List.forall_mem_nil _) rC1275
theorem pC1276 : scC12.TieOK qC1276 := PB.run_ok hC12 (List.forall_mem_nil _) rC1276
theorem pC1277 : scC12.TieOK qC1277 := PB.run_ok hC12 (List.forall_mem_nil _) rC1277
theorem pC1278 : scC12.TieOK qC1278 := PB.run_ok hC12 (List.forall_mem_nil _) rC1278
theorem pC1279 : scC12.TieOK qC1279 := PB.run_ok hC12 (List.forall_mem_nil _) rC1279
theorem pC1280 : scC12.TieOK qC1280 := PB.run_ok hC12 (List.forall_mem_nil _) rC1280
theorem pC1281 : scC12.TieOK qC1281 := PB.run_ok hC12 (List.forall_mem_nil _) rC1281
theorem pC1282 : scC12.TieOK qC1282 := PB.run_ok hC12 (List.forall_mem_nil _) rC1282
theorem pC1283 : scC12.TieOK qC1283 := PB.run_ok hC12 (List.forall_mem_nil _) rC1283
theorem pC1284 : scC12.TieOK qC1284 := PB.run_ok hC12 (List.forall_mem_nil _) rC1284
theorem pC1285 : scC12.TieOK qC1285 := PB.run_ok hC12 (List.forall_mem_nil _) rC1285
theorem pC1286 : scC12.TieOK qC1286 := PB.run_ok hC12 (List.forall_mem_nil _) rC1286
theorem pC1287 : scC12.TieOK qC1287 := PB.run_ok hC12 (List.forall_mem_nil _) rC1287
theorem pC1288 : scC12.TieOK qC1288 := PB.run_ok hC12 (List.forall_mem_nil _) rC1288
theorem pC1289 : scC12.TieOK qC1289 := PB.run_ok hC12 (List.forall_mem_nil _) rC1289
theorem pC1290 : scC12.TieOK qC1290 := PB.run_ok hC12 (List.forall_mem_nil _) rC1290
theorem pC1291 : scC12.TieOK qC1291 := PB.run_ok hC12 (List.forall_mem_nil _) rC1291
theorem pC1292 : scC12.TieOK qC1292 := PB.run_ok hC12 (List.forall_mem_nil _) rC1292
theorem pC1293 : scC12.TieOK qC1293 := PB.run_ok hC12 (List.forall_mem_nil _) rC1293
theorem pC1294 : scC12.TieOK qC1294 := PB.run_ok hC12 (List.forall_mem_nil _) rC1294
theorem pC1295 : scC12.TieOK qC1295 := PB.run_ok hC12 (List.forall_mem_nil _) rC1295
theorem pC1296 : scC12.TieOK qC1296 := PB.run_ok hC12 (List.forall_mem_nil _) rC1296
theorem pC1297 : scC12.TieOK qC1297 := PB.run_ok hC12 (List.forall_mem_nil _) rC1297
theorem pC1298 : scC12.TieOK qC1298 := PB.run_ok hC12 (List.forall_mem_nil _) rC1298
theorem pC1299 : scC12.TieOK qC1299 := PB.run_ok hC12 (List.forall_mem_nil _) rC1299
theorem pC12100 : scC12.TieOK qC12100 := PB.run_ok hC12 (List.forall_mem_nil _) rC12100
theorem pC12101 : scC12.TieOK qC12101 := PB.run_ok hC12 (List.forall_mem_nil _) rC12101
theorem pC12102 : scC12.TieOK qC12102 := PB.run_ok hC12 (List.forall_mem_nil _) rC12102
theorem pC12103 : scC12.TieOK qC12103 := PB.run_ok hC12 (List.forall_mem_nil _) rC12103
theorem pC12104 : scC12.TieOK qC12104 := PB.run_ok hC12 (List.forall_mem_nil _) rC12104
theorem pC12105 : scC12.TieOK qC12105 := PB.run_ok hC12 (List.forall_mem_nil _) rC12105
theorem pC12106 : scC12.TieOK qC12106 := PB.run_ok hC12 (List.forall_mem_nil _) rC12106
theorem pC12107 : scC12.TieOK qC12107 := PB.run_ok hC12 (List.forall_mem_nil _) rC12107
theorem pC12108 : scC12.TieOK qC12108 := PB.run_ok hC12 (List.forall_mem_nil _) rC12108
theorem pC12109 : scC12.TieOK qC12109 := PB.run_ok hC12 (List.forall_mem_nil _) rC12109
theorem pC12110 : scC12.TieOK qC12110 := PB.run_ok hC12 (List.forall_mem_nil _) rC12110
theorem pC12111 : scC12.TieOK qC12111 := PB.run_ok hC12 (List.forall_mem_nil _) rC12111
theorem pC12112 : scC12.TieOK qC12112 := PB.run_ok hC12 (List.forall_mem_nil _) rC12112
theorem pC12113 : scC12.TieOK qC12113 := PB.run_ok hC12 (List.forall_mem_nil _) rC12113
theorem pC12114 : scC12.TieOK qC12114 := PB.run_ok hC12 (List.forall_mem_nil _) rC12114
theorem pC12115 : scC12.TieOK qC12115 := PB.run_ok hC12 (List.forall_mem_nil _) rC12115
theorem pC12116 : scC12.TieOK qC12116 := PB.run_ok hC12 (List.forall_mem_nil _) rC12116
theorem pC12117 : scC12.TieOK qC12117 := PB.run_ok hC12 (List.forall_mem_nil _) rC12117
theorem pC12118 : scC12.TieOK qC12118 := PB.run_ok hC12 (List.forall_mem_nil _) rC12118
theorem pC12119 : scC12.TieOK qC12119 := PB.run_ok hC12 (List.forall_mem_nil _) rC12119
theorem pC12120 : scC12.TieOK qC12120 := PB.run_ok hC12 (List.forall_mem_nil _) rC12120
theorem pC12121 : scC12.TieOK qC12121 := PB.run_ok hC12 (List.forall_mem_nil _) rC12121
theorem pC12122 : scC12.TieOK qC12122 := PB.run_ok hC12 (List.forall_mem_nil _) rC12122
theorem pC12123 : scC12.TieOK qC12123 := PB.run_ok hC12 (List.forall_mem_nil _) rC12123
theorem pC12124 : scC12.TieOK qC12124 := PB.run_ok hC12 (List.forall_mem_nil _) rC12124
theorem pC12125 : scC12.TieOK qC12125 := PB.run_ok hC12 (List.forall_mem_cons.2 ⟨pC12124, List.forall_mem_nil _⟩) rC12125
theorem pC12126 : scC12.TieOK qC12126 := PB.run_ok hC12 (List.forall_mem_nil _) rC12126
theorem pC12127 : scC12.TieOK qC12127 := PB.run_ok hC12 (List.forall_mem_nil _) rC12127
theorem pC12128 : scC12.TieOK qC12128 := PB.run_ok hC12 (List.forall_mem_nil _) rC12128
theorem pC12129 : scC12.TieOK qC12129 := PB.run_ok hC12 (List.forall_mem_nil _) rC12129
theorem pC12130 : scC12.TieOK qC12130 := PB.run_ok hC12 (List.forall_mem_nil _) rC12130
theorem pC12131 : scC12.TieOK qC12131 := PB.run_ok hC12 (List.forall_mem_nil _) rC12131
theorem kC120 : scC12.Cl nC120 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC120
theorem kC121 : scC12.Cl nC121 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC121
theorem kC122 : scC12.Cl nC122 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC120, List.forall_mem_cons.2 ⟨kC121, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC122
theorem kC123 : scC12.Cl nC123 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC123
theorem kC124 : scC12.Cl nC124 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC122, List.forall_mem_cons.2 ⟨kC123, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC124
theorem kC125 : scC12.Cl nC125 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC125
theorem kC126 : scC12.Cl nC126 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC120, List.forall_mem_cons.2 ⟨pC121, List.forall_mem_nil _⟩⟩) cC126
theorem kC127 : scC12.Cl nC127 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC125, List.forall_mem_cons.2 ⟨kC126, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC127
theorem kC128 : scC12.Cl nC128 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC128
theorem kC129 : scC12.Cl nC129 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC129
theorem kC1210 : scC12.Cl nC1210 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC122, List.forall_mem_cons.2 ⟨pC123, List.forall_mem_nil _⟩⟩) cC1210
theorem kC1211 : scC12.Cl nC1211 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC129, List.forall_mem_cons.2 ⟨kC1210, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC1211
theorem kC1212 : scC12.Cl nC1212 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC124, List.forall_mem_cons.2 ⟨pC125, List.forall_mem_cons.2 ⟨pC126, List.forall_mem_cons.2 ⟨pC127, List.forall_mem_cons.2 ⟨pC128, List.forall_mem_cons.2 ⟨pC129, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC1212
theorem kC1213 : scC12.Cl nC1213 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1213
theorem kC1214 : scC12.Cl nC1214 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1214
theorem kC1215 : scC12.Cl nC1215 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1213, List.forall_mem_cons.2 ⟨kC1214, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC1215
theorem kC1216 : scC12.Cl nC1216 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1216
theorem kC1217 : scC12.Cl nC1217 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1211, List.forall_mem_cons.2 ⟨pC1212, List.forall_mem_cons.2 ⟨pC1214, List.forall_mem_cons.2 ⟨pC1215, List.forall_mem_nil _⟩⟩⟩⟩) cC1217
theorem kC1218 : scC12.Cl nC1218 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1218
theorem kC1219 : scC12.Cl nC1219 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1219
theorem kC1220 : scC12.Cl nC1220 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1216, List.forall_mem_cons.2 ⟨kC1217, List.forall_mem_cons.2 ⟨kC1218, List.forall_mem_cons.2 ⟨kC1219, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1210, List.forall_mem_nil _⟩) cC1220
theorem kC1221 : scC12.Cl nC1221 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1216, List.forall_mem_cons.2 ⟨pC1217, List.forall_mem_cons.2 ⟨pC1218, List.forall_mem_cons.2 ⟨pC1219, List.forall_mem_cons.2 ⟨pC1220, List.forall_mem_cons.2 ⟨pC1221, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC1221
theorem kC1222 : scC12.Cl nC1222 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1222
theorem kC1223 : scC12.Cl nC1223 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1223
theorem kC1224 : scC12.Cl nC1224 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1227, List.forall_mem_cons.2 ⟨pC1228, List.forall_mem_cons.2 ⟨pC1229, List.forall_mem_cons.2 ⟨pC1230, List.forall_mem_nil _⟩⟩⟩⟩) cC1224
theorem kC1225 : scC12.Cl nC1225 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1231, List.forall_mem_nil _⟩) cC1225
theorem kC1226 : scC12.Cl nC1226 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1232, List.forall_mem_cons.2 ⟨pC1233, List.forall_mem_nil _⟩⟩) cC1226
theorem kC1227 : scC12.Cl nC1227 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1226, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1237, List.forall_mem_nil _⟩) cC1227
theorem kC1228 : scC12.Cl nC1228 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1222, List.forall_mem_cons.2 ⟨kC1223, List.forall_mem_cons.2 ⟨kC1224, List.forall_mem_cons.2 ⟨kC1225, List.forall_mem_cons.2 ⟨kC1227, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1225, List.forall_mem_cons.2 ⟨pC1226, List.forall_mem_nil _⟩⟩) cC1228
theorem kC1229 : scC12.Cl nC1229 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1229
theorem kC1230 : scC12.Cl nC1230 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1230
theorem kC1231 : scC12.Cl nC1231 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1229, List.forall_mem_cons.2 ⟨kC1230, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC1231
theorem kC1232 : scC12.Cl nC1232 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1238, List.forall_mem_cons.2 ⟨pC1239, List.forall_mem_cons.2 ⟨pC1240, List.forall_mem_cons.2 ⟨pC1241, List.forall_mem_cons.2 ⟨pC1242, List.forall_mem_cons.2 ⟨pC1243, List.forall_mem_cons.2 ⟨pC1244, List.forall_mem_cons.2 ⟨pC1245, List.forall_mem_cons.2 ⟨pC1246, List.forall_mem_cons.2 ⟨pC1247, List.forall_mem_cons.2 ⟨pC1248, List.forall_mem_cons.2 ⟨pC1249, List.forall_mem_cons.2 ⟨pC1250, List.forall_mem_cons.2 ⟨pC1251, List.forall_mem_cons.2 ⟨pC1252, List.forall_mem_cons.2 ⟨pC1253, List.forall_mem_cons.2 ⟨pC1254, List.forall_mem_cons.2 ⟨pC1255, List.forall_mem_cons.2 ⟨pC1256, List.forall_mem_cons.2 ⟨pC1257, List.forall_mem_cons.2 ⟨pC1258, List.forall_mem_cons.2 ⟨pC1259, List.forall_mem_cons.2 ⟨pC1260, List.forall_mem_cons.2 ⟨pC1261, List.forall_mem_cons.2 ⟨pC1262, List.forall_mem_cons.2 ⟨pC1263, List.forall_mem_cons.2 ⟨pC1264, List.forall_mem_cons.2 ⟨pC1265, List.forall_mem_cons.2 ⟨pC1266, List.forall_mem_cons.2 ⟨pC1267, List.forall_mem_cons.2 ⟨pC1268, List.forall_mem_cons.2 ⟨pC1269, List.forall_mem_cons.2 ⟨pC1270, List.forall_mem_cons.2 ⟨pC1271, List.forall_mem_cons.2 ⟨pC1272, List.forall_mem_cons.2 ⟨pC1273, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1232
theorem kC1233 : scC12.Cl nC1233 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1274, List.forall_mem_cons.2 ⟨pC1275, List.forall_mem_cons.2 ⟨pC1276, List.forall_mem_cons.2 ⟨pC1277, List.forall_mem_cons.2 ⟨pC1278, List.forall_mem_cons.2 ⟨pC1279, List.forall_mem_cons.2 ⟨pC1280, List.forall_mem_cons.2 ⟨pC1281, List.forall_mem_cons.2 ⟨pC1282, List.forall_mem_cons.2 ⟨pC1283, List.forall_mem_cons.2 ⟨pC1284, List.forall_mem_cons.2 ⟨pC1285, List.forall_mem_cons.2 ⟨pC1286, List.forall_mem_cons.2 ⟨pC1287, List.forall_mem_cons.2 ⟨pC1288, List.forall_mem_cons.2 ⟨pC1289, List.forall_mem_cons.2 ⟨pC1290, List.forall_mem_cons.2 ⟨pC1291, List.forall_mem_cons.2 ⟨pC1292, List.forall_mem_cons.2 ⟨pC1293, List.forall_mem_cons.2 ⟨pC1294, List.forall_mem_cons.2 ⟨pC1295, List.forall_mem_cons.2 ⟨pC1296, List.forall_mem_cons.2 ⟨pC1297, List.forall_mem_cons.2 ⟨pC1298, List.forall_mem_cons.2 ⟨pC1299, List.forall_mem_cons.2 ⟨pC12100, List.forall_mem_cons.2 ⟨pC12101, List.forall_mem_cons.2 ⟨pC12102, List.forall_mem_cons.2 ⟨pC12103, List.forall_mem_cons.2 ⟨pC12104, List.forall_mem_cons.2 ⟨pC12105, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1233
theorem kC1234 : scC12.Cl nC1234 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC124, List.forall_mem_cons.2 ⟨kC127, List.forall_mem_cons.2 ⟨kC128, List.forall_mem_cons.2 ⟨kC1211, List.forall_mem_cons.2 ⟨kC1212, List.forall_mem_cons.2 ⟨kC1215, List.forall_mem_cons.2 ⟨kC1220, List.forall_mem_cons.2 ⟨kC1221, List.forall_mem_cons.2 ⟨kC1228, List.forall_mem_cons.2 ⟨kC1231, List.forall_mem_cons.2 ⟨kC1232, List.forall_mem_cons.2 ⟨kC1233, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1222, List.forall_mem_cons.2 ⟨pC1223, List.forall_mem_cons.2 ⟨pC1224, List.forall_mem_nil _⟩⟩⟩) cC1234
theorem kC1235 : scC12.Cl (root true 36) := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1234, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1235
theorem kC1236 : scC12.Cl nC1236 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1236
theorem kC1237 : scC12.Cl nC1237 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1237
theorem kC1238 : scC12.Cl nC1238 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1236, List.forall_mem_cons.2 ⟨kC1237, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC12106, List.forall_mem_nil _⟩) cC1238
theorem kC1239 : scC12.Cl nC1239 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC12107, List.forall_mem_cons.2 ⟨pC12108, List.forall_mem_cons.2 ⟨pC12109, List.forall_mem_cons.2 ⟨pC12110, List.forall_mem_cons.2 ⟨pC12111, List.forall_mem_cons.2 ⟨pC12112, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC1239
theorem kC1240 : scC12.Cl nC1240 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC12113, List.forall_mem_cons.2 ⟨pC12114, List.forall_mem_nil _⟩⟩) cC1240
theorem kC1241 : scC12.Cl nC1241 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC12115, List.forall_mem_nil _⟩) cC1241
theorem kC1242 : scC12.Cl nC1242 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC12120, List.forall_mem_nil _⟩) cC1242
theorem kC1243 : scC12.Cl nC1243 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC12121, List.forall_mem_cons.2 ⟨pC12122, List.forall_mem_cons.2 ⟨pC12123, List.forall_mem_cons.2 ⟨pC12125, List.forall_mem_cons.2 ⟨pC12126, List.forall_mem_cons.2 ⟨pC12127, List.forall_mem_cons.2 ⟨pC12128, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC1243
theorem kC1244 : scC12.Cl nC1244 := SB.run_ok hC12 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1244
theorem kC1245 : scC12.Cl nC1245 := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1238, List.forall_mem_cons.2 ⟨kC1239, List.forall_mem_cons.2 ⟨kC1240, List.forall_mem_cons.2 ⟨kC1241, List.forall_mem_cons.2 ⟨kC1242, List.forall_mem_cons.2 ⟨kC1243, List.forall_mem_cons.2 ⟨kC1244, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC12116, List.forall_mem_cons.2 ⟨pC12117, List.forall_mem_cons.2 ⟨pC12118, List.forall_mem_cons.2 ⟨pC12119, List.forall_mem_cons.2 ⟨pC12129, List.forall_mem_cons.2 ⟨pC12130, List.forall_mem_cons.2 ⟨pC12131, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC1245
theorem kC1246 : scC12.Cl (root false 36) := SB.run_ok hC12 (List.forall_mem_cons.2 ⟨kC1245, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1246

/-- **Box C12.** -/
theorem boxC12 : BoxOK 432327972041 434596730943 0 :=
  runsC12.box (C := scC12) (x := 434596730943) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC12.top 22428 36 184 = true by decide +kernel) kC1235 kC1246

end AK
