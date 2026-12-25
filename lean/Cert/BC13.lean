import AK.Boxes
import Cert.RC130
import Cert.RC131
import Cert.RC132
import Cert.RC133
import Cert.RC134
import Cert.RC135
import Cert.RC136
import Cert.TC131
import Cert.TC132
import Cert.TC133
import Cert.TC134
import Cert.TC135
import Cert.TC136

/-! # Box C13: biases from 0.3952634 to 0.3970000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC13 : RunsG tabC13 22424 bdC13 brC13 10 where
  half := halfC13
  bd := bdcC13
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC13⟩
  small := smallC13
  rows := fun k hk => by
    have hk : k < 231 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC131⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC132⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC133⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC134⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC135⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC136⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC137⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC138⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC139⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1310⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1311⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1312⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1313⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1314⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1315⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1316⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1317⟩
    rcases Nat.lt_or_ge k 180 with h | h
    · exact ⟨170, 10, by omega, by omega, rowsC1318⟩
    rcases Nat.lt_or_ge k 190 with h | h
    · exact ⟨180, 10, by omega, by omega, rowsC1319⟩
    rcases Nat.lt_or_ge k 200 with h | h
    · exact ⟨190, 10, by omega, by omega, rowsC1320⟩
    rcases Nat.lt_or_ge k 210 with h | h
    · exact ⟨200, 10, by omega, by omega, rowsC1321⟩
    rcases Nat.lt_or_ge k 220 with h | h
    · exact ⟨210, 10, by omega, by omega, rowsC1322⟩
    rcases Nat.lt_or_ge k 230 with h | h
    · exact ⟨220, 10, by omega, by omega, rowsC1323⟩
    exact ⟨230, 1, by omega, by omega, rowsC1324⟩
  len := lenC13
  cant := cantC13
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC13⟩
  fits := fitsC13
  pos := posC13

theorem hC13 : nth scC13.h 0 = 0 := by decide +kernel

theorem pC130 : scC13.TieOK qC130 := PB.run_ok hC13 (List.forall_mem_nil _) rC130
theorem pC131 : scC13.TieOK qC131 := PB.run_ok hC13 (List.forall_mem_nil _) rC131
theorem pC132 : scC13.TieOK qC132 := PB.run_ok hC13 (List.forall_mem_nil _) rC132
theorem pC133 : scC13.TieOK qC133 := PB.run_ok hC13 (List.forall_mem_nil _) rC133
theorem pC134 : scC13.TieOK qC134 := PB.run_ok hC13 (List.forall_mem_nil _) rC134
theorem pC135 : scC13.TieOK qC135 := PB.run_ok hC13 (List.forall_mem_nil _) rC135
theorem pC136 : scC13.TieOK qC136 := PB.run_ok hC13 (List.forall_mem_nil _) rC136
theorem pC137 : scC13.TieOK qC137 := PB.run_ok hC13 (List.forall_mem_nil _) rC137
theorem pC138 : scC13.TieOK qC138 := PB.run_ok hC13 (List.forall_mem_nil _) rC138
theorem pC139 : scC13.TieOK qC139 := PB.run_ok hC13 (List.forall_mem_nil _) rC139
theorem pC1310 : scC13.TieOK qC1310 := PB.run_ok hC13 (List.forall_mem_nil _) rC1310
theorem pC1311 : scC13.TieOK qC1311 := PB.run_ok hC13 (List.forall_mem_nil _) rC1311
theorem pC1312 : scC13.TieOK qC1312 := PB.run_ok hC13 (List.forall_mem_nil _) rC1312
theorem pC1313 : scC13.TieOK qC1313 := PB.run_ok hC13 (List.forall_mem_nil _) rC1313
theorem pC1314 : scC13.TieOK qC1314 := PB.run_ok hC13 (List.forall_mem_nil _) rC1314
theorem pC1315 : scC13.TieOK qC1315 := PB.run_ok hC13 (List.forall_mem_nil _) rC1315
theorem pC1316 : scC13.TieOK qC1316 := PB.run_ok hC13 (List.forall_mem_nil _) rC1316
theorem pC1317 : scC13.TieOK qC1317 := PB.run_ok hC13 (List.forall_mem_cons.2 ⟨pC1316, List.forall_mem_nil _⟩) rC1317
theorem pC1318 : scC13.TieOK qC1318 := PB.run_ok hC13 (List.forall_mem_nil _) rC1318
theorem pC1319 : scC13.TieOK qC1319 := PB.run_ok hC13 (List.forall_mem_nil _) rC1319
theorem pC1320 : scC13.TieOK qC1320 := PB.run_ok hC13 (List.forall_mem_nil _) rC1320
theorem pC1321 : scC13.TieOK qC1321 := PB.run_ok hC13 (List.forall_mem_nil _) rC1321
theorem pC1322 : scC13.TieOK qC1322 := PB.run_ok hC13 (List.forall_mem_nil _) rC1322
theorem pC1323 : scC13.TieOK qC1323 := PB.run_ok hC13 (List.forall_mem_nil _) rC1323
theorem pC1324 : scC13.TieOK qC1324 := PB.run_ok hC13 (List.forall_mem_nil _) rC1324
theorem pC1325 : scC13.TieOK qC1325 := PB.run_ok hC13 (List.forall_mem_nil _) rC1325
theorem pC1326 : scC13.TieOK qC1326 := PB.run_ok hC13 (List.forall_mem_nil _) rC1326
theorem pC1327 : scC13.TieOK qC1327 := PB.run_ok hC13 (List.forall_mem_nil _) rC1327
theorem pC1328 : scC13.TieOK qC1328 := PB.run_ok hC13 (List.forall_mem_nil _) rC1328
theorem pC1329 : scC13.TieOK qC1329 := PB.run_ok hC13 (List.forall_mem_nil _) rC1329
theorem pC1330 : scC13.TieOK qC1330 := PB.run_ok hC13 (List.forall_mem_cons.2 ⟨pC1329, List.forall_mem_nil _⟩) rC1330
theorem pC1331 : scC13.TieOK qC1331 := PB.run_ok hC13 (List.forall_mem_nil _) rC1331
theorem pC1332 : scC13.TieOK qC1332 := PB.run_ok hC13 (List.forall_mem_nil _) rC1332
theorem pC1333 : scC13.TieOK qC1333 := PB.run_ok hC13 (List.forall_mem_nil _) rC1333
theorem pC1334 : scC13.TieOK qC1334 := PB.run_ok hC13 (List.forall_mem_nil _) rC1334
theorem pC1335 : scC13.TieOK qC1335 := PB.run_ok hC13 (List.forall_mem_nil _) rC1335
theorem pC1336 : scC13.TieOK qC1336 := PB.run_ok hC13 (List.forall_mem_nil _) rC1336
theorem pC1337 : scC13.TieOK qC1337 := PB.run_ok hC13 (List.forall_mem_nil _) rC1337
theorem pC1338 : scC13.TieOK qC1338 := PB.run_ok hC13 (List.forall_mem_nil _) rC1338
theorem pC1339 : scC13.TieOK qC1339 := PB.run_ok hC13 (List.forall_mem_nil _) rC1339
theorem pC1340 : scC13.TieOK qC1340 := PB.run_ok hC13 (List.forall_mem_nil _) rC1340
theorem pC1341 : scC13.TieOK qC1341 := PB.run_ok hC13 (List.forall_mem_cons.2 ⟨pC1338, List.forall_mem_cons.2 ⟨pC1339, List.forall_mem_cons.2 ⟨pC1340, List.forall_mem_nil _⟩⟩⟩) rC1341
theorem pC1342 : scC13.TieOK qC1342 := PB.run_ok hC13 (List.forall_mem_nil _) rC1342
theorem pC1343 : scC13.TieOK qC1343 := PB.run_ok hC13 (List.forall_mem_nil _) rC1343
theorem pC1344 : scC13.TieOK qC1344 := PB.run_ok hC13 (List.forall_mem_nil _) rC1344
theorem pC1345 : scC13.TieOK qC1345 := PB.run_ok hC13 (List.forall_mem_nil _) rC1345
theorem pC1346 : scC13.TieOK qC1346 := PB.run_ok hC13 (List.forall_mem_nil _) rC1346
theorem pC1347 : scC13.TieOK qC1347 := PB.run_ok hC13 (List.forall_mem_nil _) rC1347
theorem pC1348 : scC13.TieOK qC1348 := PB.run_ok hC13 (List.forall_mem_nil _) rC1348
theorem pC1349 : scC13.TieOK qC1349 := PB.run_ok hC13 (List.forall_mem_nil _) rC1349
theorem pC1350 : scC13.TieOK qC1350 := PB.run_ok hC13 (List.forall_mem_nil _) rC1350
theorem pC1351 : scC13.TieOK qC1351 := PB.run_ok hC13 (List.forall_mem_nil _) rC1351
theorem pC1352 : scC13.TieOK qC1352 := PB.run_ok hC13 (List.forall_mem_nil _) rC1352
theorem pC1353 : scC13.TieOK qC1353 := PB.run_ok hC13 (List.forall_mem_nil _) rC1353
theorem pC1354 : scC13.TieOK qC1354 := PB.run_ok hC13 (List.forall_mem_nil _) rC1354
theorem pC1355 : scC13.TieOK qC1355 := PB.run_ok hC13 (List.forall_mem_nil _) rC1355
theorem pC1356 : scC13.TieOK qC1356 := PB.run_ok hC13 (List.forall_mem_nil _) rC1356
theorem pC1357 : scC13.TieOK qC1357 := PB.run_ok hC13 (List.forall_mem_nil _) rC1357
theorem pC1358 : scC13.TieOK qC1358 := PB.run_ok hC13 (List.forall_mem_nil _) rC1358
theorem pC1359 : scC13.TieOK qC1359 := PB.run_ok hC13 (List.forall_mem_nil _) rC1359
theorem pC1360 : scC13.TieOK qC1360 := PB.run_ok hC13 (List.forall_mem_nil _) rC1360
theorem pC1361 : scC13.TieOK qC1361 := PB.run_ok hC13 (List.forall_mem_nil _) rC1361
theorem pC1362 : scC13.TieOK qC1362 := PB.run_ok hC13 (List.forall_mem_nil _) rC1362
theorem pC1363 : scC13.TieOK qC1363 := PB.run_ok hC13 (List.forall_mem_nil _) rC1363
theorem pC1364 : scC13.TieOK qC1364 := PB.run_ok hC13 (List.forall_mem_nil _) rC1364
theorem pC1365 : scC13.TieOK qC1365 := PB.run_ok hC13 (List.forall_mem_nil _) rC1365
theorem pC1366 : scC13.TieOK qC1366 := PB.run_ok hC13 (List.forall_mem_nil _) rC1366
theorem pC1367 : scC13.TieOK qC1367 := PB.run_ok hC13 (List.forall_mem_nil _) rC1367
theorem pC1368 : scC13.TieOK qC1368 := PB.run_ok hC13 (List.forall_mem_nil _) rC1368
theorem pC1369 : scC13.TieOK qC1369 := PB.run_ok hC13 (List.forall_mem_nil _) rC1369
theorem pC1370 : scC13.TieOK qC1370 := PB.run_ok hC13 (List.forall_mem_nil _) rC1370
theorem pC1371 : scC13.TieOK qC1371 := PB.run_ok hC13 (List.forall_mem_nil _) rC1371
theorem pC1372 : scC13.TieOK qC1372 := PB.run_ok hC13 (List.forall_mem_nil _) rC1372
theorem pC1373 : scC13.TieOK qC1373 := PB.run_ok hC13 (List.forall_mem_nil _) rC1373
theorem pC1374 : scC13.TieOK qC1374 := PB.run_ok hC13 (List.forall_mem_nil _) rC1374
theorem pC1375 : scC13.TieOK qC1375 := PB.run_ok hC13 (List.forall_mem_nil _) rC1375
theorem pC1376 : scC13.TieOK qC1376 := PB.run_ok hC13 (List.forall_mem_nil _) rC1376
theorem pC1377 : scC13.TieOK qC1377 := PB.run_ok hC13 (List.forall_mem_nil _) rC1377
theorem pC1378 : scC13.TieOK qC1378 := PB.run_ok hC13 (List.forall_mem_nil _) rC1378
theorem pC1379 : scC13.TieOK qC1379 := PB.run_ok hC13 (List.forall_mem_nil _) rC1379
theorem pC1380 : scC13.TieOK qC1380 := PB.run_ok hC13 (List.forall_mem_nil _) rC1380
theorem pC1381 : scC13.TieOK qC1381 := PB.run_ok hC13 (List.forall_mem_nil _) rC1381
theorem pC1382 : scC13.TieOK qC1382 := PB.run_ok hC13 (List.forall_mem_nil _) rC1382
theorem pC1383 : scC13.TieOK qC1383 := PB.run_ok hC13 (List.forall_mem_nil _) rC1383
theorem pC1384 : scC13.TieOK qC1384 := PB.run_ok hC13 (List.forall_mem_nil _) rC1384
theorem pC1385 : scC13.TieOK qC1385 := PB.run_ok hC13 (List.forall_mem_nil _) rC1385
theorem pC1386 : scC13.TieOK qC1386 := PB.run_ok hC13 (List.forall_mem_nil _) rC1386
theorem pC1387 : scC13.TieOK qC1387 := PB.run_ok hC13 (List.forall_mem_nil _) rC1387
theorem pC1388 : scC13.TieOK qC1388 := PB.run_ok hC13 (List.forall_mem_nil _) rC1388
theorem pC1389 : scC13.TieOK qC1389 := PB.run_ok hC13 (List.forall_mem_nil _) rC1389
theorem pC1390 : scC13.TieOK qC1390 := PB.run_ok hC13 (List.forall_mem_nil _) rC1390
theorem pC1391 : scC13.TieOK qC1391 := PB.run_ok hC13 (List.forall_mem_nil _) rC1391
theorem pC1392 : scC13.TieOK qC1392 := PB.run_ok hC13 (List.forall_mem_nil _) rC1392
theorem pC1393 : scC13.TieOK qC1393 := PB.run_ok hC13 (List.forall_mem_nil _) rC1393
theorem pC1394 : scC13.TieOK qC1394 := PB.run_ok hC13 (List.forall_mem_nil _) rC1394
theorem pC1395 : scC13.TieOK qC1395 := PB.run_ok hC13 (List.forall_mem_nil _) rC1395
theorem pC1396 : scC13.TieOK qC1396 := PB.run_ok hC13 (List.forall_mem_nil _) rC1396
theorem pC1397 : scC13.TieOK qC1397 := PB.run_ok hC13 (List.forall_mem_nil _) rC1397
theorem pC1398 : scC13.TieOK qC1398 := PB.run_ok hC13 (List.forall_mem_nil _) rC1398
theorem pC1399 : scC13.TieOK qC1399 := PB.run_ok hC13 (List.forall_mem_nil _) rC1399
theorem pC13100 : scC13.TieOK qC13100 := PB.run_ok hC13 (List.forall_mem_nil _) rC13100
theorem pC13101 : scC13.TieOK qC13101 := PB.run_ok hC13 (List.forall_mem_nil _) rC13101
theorem pC13102 : scC13.TieOK qC13102 := PB.run_ok hC13 (List.forall_mem_nil _) rC13102
theorem pC13103 : scC13.TieOK qC13103 := PB.run_ok hC13 (List.forall_mem_nil _) rC13103
theorem pC13104 : scC13.TieOK qC13104 := PB.run_ok hC13 (List.forall_mem_nil _) rC13104
theorem pC13105 : scC13.TieOK qC13105 := PB.run_ok hC13 (List.forall_mem_nil _) rC13105
theorem pC13106 : scC13.TieOK qC13106 := PB.run_ok hC13 (List.forall_mem_nil _) rC13106
theorem pC13107 : scC13.TieOK qC13107 := PB.run_ok hC13 (List.forall_mem_nil _) rC13107
theorem pC13108 : scC13.TieOK qC13108 := PB.run_ok hC13 (List.forall_mem_nil _) rC13108
theorem pC13109 : scC13.TieOK qC13109 := PB.run_ok hC13 (List.forall_mem_nil _) rC13109
theorem pC13110 : scC13.TieOK qC13110 := PB.run_ok hC13 (List.forall_mem_nil _) rC13110
theorem pC13111 : scC13.TieOK qC13111 := PB.run_ok hC13 (List.forall_mem_nil _) rC13111
theorem pC13112 : scC13.TieOK qC13112 := PB.run_ok hC13 (List.forall_mem_nil _) rC13112
theorem pC13113 : scC13.TieOK qC13113 := PB.run_ok hC13 (List.forall_mem_nil _) rC13113
theorem pC13114 : scC13.TieOK qC13114 := PB.run_ok hC13 (List.forall_mem_nil _) rC13114
theorem pC13115 : scC13.TieOK qC13115 := PB.run_ok hC13 (List.forall_mem_nil _) rC13115
theorem pC13116 : scC13.TieOK qC13116 := PB.run_ok hC13 (List.forall_mem_nil _) rC13116
theorem pC13117 : scC13.TieOK qC13117 := PB.run_ok hC13 (List.forall_mem_nil _) rC13117
theorem pC13118 : scC13.TieOK qC13118 := PB.run_ok hC13 (List.forall_mem_nil _) rC13118
theorem pC13119 : scC13.TieOK qC13119 := PB.run_ok hC13 (List.forall_mem_nil _) rC13119
theorem pC13120 : scC13.TieOK qC13120 := PB.run_ok hC13 (List.forall_mem_cons.2 ⟨pC13119, List.forall_mem_nil _⟩) rC13120
theorem pC13121 : scC13.TieOK qC13121 := PB.run_ok hC13 (List.forall_mem_nil _) rC13121
theorem pC13122 : scC13.TieOK qC13122 := PB.run_ok hC13 (List.forall_mem_nil _) rC13122
theorem pC13123 : scC13.TieOK qC13123 := PB.run_ok hC13 (List.forall_mem_nil _) rC13123
theorem pC13124 : scC13.TieOK qC13124 := PB.run_ok hC13 (List.forall_mem_nil _) rC13124
theorem pC13125 : scC13.TieOK qC13125 := PB.run_ok hC13 (List.forall_mem_nil _) rC13125
theorem pC13126 : scC13.TieOK qC13126 := PB.run_ok hC13 (List.forall_mem_nil _) rC13126
theorem pC13127 : scC13.TieOK qC13127 := PB.run_ok hC13 (List.forall_mem_nil _) rC13127
theorem pC13128 : scC13.TieOK qC13128 := PB.run_ok hC13 (List.forall_mem_nil _) rC13128
theorem pC13129 : scC13.TieOK qC13129 := PB.run_ok hC13 (List.forall_mem_nil _) rC13129
theorem pC13130 : scC13.TieOK qC13130 := PB.run_ok hC13 (List.forall_mem_nil _) rC13130
theorem pC13131 : scC13.TieOK qC13131 := PB.run_ok hC13 (List.forall_mem_nil _) rC13131
theorem pC13132 : scC13.TieOK qC13132 := PB.run_ok hC13 (List.forall_mem_nil _) rC13132
theorem pC13133 : scC13.TieOK qC13133 := PB.run_ok hC13 (List.forall_mem_nil _) rC13133
theorem kC130 : scC13.Cl nC130 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC130
theorem kC131 : scC13.Cl nC131 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC130, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC131
theorem kC132 : scC13.Cl nC132 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC130, List.forall_mem_cons.2 ⟨pC131, List.forall_mem_cons.2 ⟨pC132, List.forall_mem_cons.2 ⟨pC133, List.forall_mem_cons.2 ⟨pC134, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC132
theorem kC133 : scC13.Cl nC133 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC133
theorem kC134 : scC13.Cl nC134 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC133, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC134
theorem kC135 : scC13.Cl nC135 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC135, List.forall_mem_cons.2 ⟨pC136, List.forall_mem_cons.2 ⟨pC137, List.forall_mem_cons.2 ⟨pC138, List.forall_mem_cons.2 ⟨pC139, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC135
theorem kC136 : scC13.Cl nC136 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1310, List.forall_mem_cons.2 ⟨pC1311, List.forall_mem_cons.2 ⟨pC1312, List.forall_mem_cons.2 ⟨pC1313, List.forall_mem_cons.2 ⟨pC1314, List.forall_mem_cons.2 ⟨pC1315, List.forall_mem_cons.2 ⟨pC1317, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC136
theorem kC137 : scC13.Cl nC137 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC137
theorem kC138 : scC13.Cl nC138 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC138
theorem kC139 : scC13.Cl nC139 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC138, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC139
theorem kC1310 : scC13.Cl nC1310 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1318, List.forall_mem_cons.2 ⟨pC1319, List.forall_mem_cons.2 ⟨pC1320, List.forall_mem_cons.2 ⟨pC1321, List.forall_mem_cons.2 ⟨pC1322, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC1310
theorem kC1311 : scC13.Cl nC1311 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1323, List.forall_mem_cons.2 ⟨pC1324, List.forall_mem_cons.2 ⟨pC1325, List.forall_mem_cons.2 ⟨pC1326, List.forall_mem_cons.2 ⟨pC1327, List.forall_mem_cons.2 ⟨pC1328, List.forall_mem_cons.2 ⟨pC1330, List.forall_mem_cons.2 ⟨pC1331, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1311
theorem kC1312 : scC13.Cl nC1312 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1312
theorem kC1313 : scC13.Cl nC1313 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1332, List.forall_mem_cons.2 ⟨pC1333, List.forall_mem_cons.2 ⟨pC1334, List.forall_mem_cons.2 ⟨pC1335, List.forall_mem_cons.2 ⟨pC1336, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC1313
theorem kC1314 : scC13.Cl nC1314 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1337, List.forall_mem_nil _⟩) cC1314
theorem kC1315 : scC13.Cl nC1315 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1315
theorem kC1316 : scC13.Cl nC1316 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1316
theorem kC1317 : scC13.Cl nC1317 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1316, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1317
theorem kC1318 : scC13.Cl nC1318 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1310, List.forall_mem_cons.2 ⟨kC1311, List.forall_mem_cons.2 ⟨kC1312, List.forall_mem_cons.2 ⟨kC1313, List.forall_mem_cons.2 ⟨kC1314, List.forall_mem_cons.2 ⟨kC1315, List.forall_mem_cons.2 ⟨kC1317, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1341, List.forall_mem_nil _⟩) cC1318
theorem kC1319 : scC13.Cl nC1319 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1319
theorem kC1320 : scC13.Cl nC1320 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1342, List.forall_mem_cons.2 ⟨pC1343, List.forall_mem_cons.2 ⟨pC1344, List.forall_mem_cons.2 ⟨pC1345, List.forall_mem_cons.2 ⟨pC1346, List.forall_mem_cons.2 ⟨pC1347, List.forall_mem_cons.2 ⟨pC1348, List.forall_mem_cons.2 ⟨pC1349, List.forall_mem_cons.2 ⟨pC1350, List.forall_mem_cons.2 ⟨pC1351, List.forall_mem_cons.2 ⟨pC1352, List.forall_mem_cons.2 ⟨pC1353, List.forall_mem_cons.2 ⟨pC1354, List.forall_mem_cons.2 ⟨pC1355, List.forall_mem_cons.2 ⟨pC1356, List.forall_mem_cons.2 ⟨pC1357, List.forall_mem_cons.2 ⟨pC1358, List.forall_mem_cons.2 ⟨pC1359, List.forall_mem_cons.2 ⟨pC1360, List.forall_mem_cons.2 ⟨pC1361, List.forall_mem_cons.2 ⟨pC1362, List.forall_mem_cons.2 ⟨pC1363, List.forall_mem_cons.2 ⟨pC1364, List.forall_mem_cons.2 ⟨pC1365, List.forall_mem_cons.2 ⟨pC1366, List.forall_mem_cons.2 ⟨pC1367, List.forall_mem_cons.2 ⟨pC1368, List.forall_mem_cons.2 ⟨pC1369, List.forall_mem_cons.2 ⟨pC1370, List.forall_mem_cons.2 ⟨pC1371, List.forall_mem_cons.2 ⟨pC1372, List.forall_mem_cons.2 ⟨pC1373, List.forall_mem_cons.2 ⟨pC1374, List.forall_mem_cons.2 ⟨pC1375, List.forall_mem_cons.2 ⟨pC1376, List.forall_mem_cons.2 ⟨pC1377, List.forall_mem_cons.2 ⟨pC1378, List.forall_mem_cons.2 ⟨pC1379, List.forall_mem_cons.2 ⟨pC1380, List.forall_mem_cons.2 ⟨pC1381, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1320
theorem kC1321 : scC13.Cl nC1321 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1382, List.forall_mem_cons.2 ⟨pC1383, List.forall_mem_cons.2 ⟨pC1384, List.forall_mem_cons.2 ⟨pC1385, List.forall_mem_cons.2 ⟨pC1386, List.forall_mem_cons.2 ⟨pC1387, List.forall_mem_cons.2 ⟨pC1388, List.forall_mem_cons.2 ⟨pC1389, List.forall_mem_cons.2 ⟨pC1390, List.forall_mem_cons.2 ⟨pC1391, List.forall_mem_cons.2 ⟨pC1392, List.forall_mem_cons.2 ⟨pC1393, List.forall_mem_cons.2 ⟨pC1394, List.forall_mem_cons.2 ⟨pC1395, List.forall_mem_cons.2 ⟨pC1396, List.forall_mem_cons.2 ⟨pC1397, List.forall_mem_cons.2 ⟨pC1398, List.forall_mem_cons.2 ⟨pC1399, List.forall_mem_cons.2 ⟨pC13100, List.forall_mem_cons.2 ⟨pC13101, List.forall_mem_cons.2 ⟨pC13102, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1321
theorem kC1322 : scC13.Cl nC1322 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1319, List.forall_mem_cons.2 ⟨kC1320, List.forall_mem_cons.2 ⟨kC1321, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_nil _) cC1322
theorem kC1323 : scC13.Cl (root true 36) := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC131, List.forall_mem_cons.2 ⟨kC132, List.forall_mem_cons.2 ⟨kC134, List.forall_mem_cons.2 ⟨kC135, List.forall_mem_cons.2 ⟨kC136, List.forall_mem_cons.2 ⟨kC137, List.forall_mem_cons.2 ⟨kC139, List.forall_mem_cons.2 ⟨kC1318, List.forall_mem_cons.2 ⟨kC1322, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC1323
theorem kC1324 : scC13.Cl nC1324 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC13103, List.forall_mem_cons.2 ⟨pC13104, List.forall_mem_cons.2 ⟨pC13105, List.forall_mem_nil _⟩⟩⟩) cC1324
theorem kC1325 : scC13.Cl nC1325 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC13114, List.forall_mem_cons.2 ⟨pC13115, List.forall_mem_cons.2 ⟨pC13116, List.forall_mem_cons.2 ⟨pC13117, List.forall_mem_cons.2 ⟨pC13118, List.forall_mem_cons.2 ⟨pC13120, List.forall_mem_cons.2 ⟨pC13121, List.forall_mem_cons.2 ⟨pC13122, List.forall_mem_cons.2 ⟨pC13123, List.forall_mem_cons.2 ⟨pC13124, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1325
theorem kC1326 : scC13.Cl nC1326 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC13125, List.forall_mem_nil _⟩) cC1326
theorem kC1327 : scC13.Cl nC1327 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1324, List.forall_mem_cons.2 ⟨kC1325, List.forall_mem_cons.2 ⟨kC1326, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC13106, List.forall_mem_cons.2 ⟨pC13107, List.forall_mem_cons.2 ⟨pC13108, List.forall_mem_cons.2 ⟨pC13109, List.forall_mem_cons.2 ⟨pC13110, List.forall_mem_cons.2 ⟨pC13111, List.forall_mem_cons.2 ⟨pC13112, List.forall_mem_cons.2 ⟨pC13113, List.forall_mem_cons.2 ⟨pC13126, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1327
theorem kC1328 : scC13.Cl nC1328 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC13127, List.forall_mem_cons.2 ⟨pC13128, List.forall_mem_cons.2 ⟨pC13129, List.forall_mem_cons.2 ⟨pC13130, List.forall_mem_nil _⟩⟩⟩⟩) cC1328
theorem kC1329 : scC13.Cl nC1329 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1328, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC13131, List.forall_mem_nil _⟩) cC1329
theorem kC1330 : scC13.Cl nC1330 := SB.run_ok hC13 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC13132, List.forall_mem_nil _⟩) cC1330
theorem kC1331 : scC13.Cl nC1331 := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1327, List.forall_mem_cons.2 ⟨kC1329, List.forall_mem_cons.2 ⟨kC1330, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC13133, List.forall_mem_nil _⟩) cC1331
theorem kC1332 : scC13.Cl (root false 36) := SB.run_ok hC13 (List.forall_mem_cons.2 ⟨kC1331, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1332

/-- **Box C13.** -/
theorem boxC13 : BoxOK 434596730942 436506116228 0 :=
  runsC13.box (C := scC13) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC13.top 22424 36 184 = true by decide +kernel) kC1323 kC1332

end AK
