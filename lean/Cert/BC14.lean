import AK.Boxes
import Cert.RC140
import Cert.RC141
import Cert.RC142
import Cert.RC143
import Cert.RC144
import Cert.RC145
import Cert.RC146
import Cert.TC141
import Cert.TC142
import Cert.TC143
import Cert.TC144

/-! # Box C14: biases from 0.3970000 to 0.3985000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC14 : RunsG tabC14 22253 bdC14 brC14 10 where
  half := halfC14
  bd := bdcC14
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC14⟩
  small := smallC14
  rows := fun k hk => by
    have hk : k < 231 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC141⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC142⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC143⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC144⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC145⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC146⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC147⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC148⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC149⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1410⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1411⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1412⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1413⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1414⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1415⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1416⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1417⟩
    rcases Nat.lt_or_ge k 180 with h | h
    · exact ⟨170, 10, by omega, by omega, rowsC1418⟩
    rcases Nat.lt_or_ge k 190 with h | h
    · exact ⟨180, 10, by omega, by omega, rowsC1419⟩
    rcases Nat.lt_or_ge k 200 with h | h
    · exact ⟨190, 10, by omega, by omega, rowsC1420⟩
    rcases Nat.lt_or_ge k 210 with h | h
    · exact ⟨200, 10, by omega, by omega, rowsC1421⟩
    rcases Nat.lt_or_ge k 220 with h | h
    · exact ⟨210, 10, by omega, by omega, rowsC1422⟩
    rcases Nat.lt_or_ge k 230 with h | h
    · exact ⟨220, 10, by omega, by omega, rowsC1423⟩
    exact ⟨230, 1, by omega, by omega, rowsC1424⟩
  len := lenC14
  cant := cantC14
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC14⟩
  fits := fitsC14
  pos := posC14

theorem hC14 : nth scC14.h 0 = 0 := by decide +kernel

theorem pC140 : scC14.TieOK qC140 := PB.run_ok hC14 (List.forall_mem_nil _) rC140
theorem pC141 : scC14.TieOK qC141 := PB.run_ok hC14 (List.forall_mem_nil _) rC141
theorem pC142 : scC14.TieOK qC142 := PB.run_ok hC14 (List.forall_mem_nil _) rC142
theorem pC143 : scC14.TieOK qC143 := PB.run_ok hC14 (List.forall_mem_nil _) rC143
theorem pC144 : scC14.TieOK qC144 := PB.run_ok hC14 (List.forall_mem_nil _) rC144
theorem pC145 : scC14.TieOK qC145 := PB.run_ok hC14 (List.forall_mem_nil _) rC145
theorem pC146 : scC14.TieOK qC146 := PB.run_ok hC14 (List.forall_mem_cons.2 ⟨pC145, List.forall_mem_nil _⟩) rC146
theorem pC147 : scC14.TieOK qC147 := PB.run_ok hC14 (List.forall_mem_nil _) rC147
theorem pC148 : scC14.TieOK qC148 := PB.run_ok hC14 (List.forall_mem_nil _) rC148
theorem pC149 : scC14.TieOK qC149 := PB.run_ok hC14 (List.forall_mem_nil _) rC149
theorem pC1410 : scC14.TieOK qC1410 := PB.run_ok hC14 (List.forall_mem_nil _) rC1410
theorem pC1411 : scC14.TieOK qC1411 := PB.run_ok hC14 (List.forall_mem_nil _) rC1411
theorem pC1412 : scC14.TieOK qC1412 := PB.run_ok hC14 (List.forall_mem_nil _) rC1412
theorem pC1413 : scC14.TieOK qC1413 := PB.run_ok hC14 (List.forall_mem_nil _) rC1413
theorem pC1414 : scC14.TieOK qC1414 := PB.run_ok hC14 (List.forall_mem_nil _) rC1414
theorem pC1415 : scC14.TieOK qC1415 := PB.run_ok hC14 (List.forall_mem_cons.2 ⟨pC1414, List.forall_mem_nil _⟩) rC1415
theorem pC1416 : scC14.TieOK qC1416 := PB.run_ok hC14 (List.forall_mem_nil _) rC1416
theorem pC1417 : scC14.TieOK qC1417 := PB.run_ok hC14 (List.forall_mem_nil _) rC1417
theorem pC1418 : scC14.TieOK qC1418 := PB.run_ok hC14 (List.forall_mem_nil _) rC1418
theorem pC1419 : scC14.TieOK qC1419 := PB.run_ok hC14 (List.forall_mem_nil _) rC1419
theorem pC1420 : scC14.TieOK qC1420 := PB.run_ok hC14 (List.forall_mem_nil _) rC1420
theorem pC1421 : scC14.TieOK qC1421 := PB.run_ok hC14 (List.forall_mem_nil _) rC1421
theorem pC1422 : scC14.TieOK qC1422 := PB.run_ok hC14 (List.forall_mem_nil _) rC1422
theorem pC1423 : scC14.TieOK qC1423 := PB.run_ok hC14 (List.forall_mem_nil _) rC1423
theorem pC1424 : scC14.TieOK qC1424 := PB.run_ok hC14 (List.forall_mem_nil _) rC1424
theorem pC1425 : scC14.TieOK qC1425 := PB.run_ok hC14 (List.forall_mem_nil _) rC1425
theorem pC1426 : scC14.TieOK qC1426 := PB.run_ok hC14 (List.forall_mem_cons.2 ⟨pC1425, List.forall_mem_nil _⟩) rC1426
theorem pC1427 : scC14.TieOK qC1427 := PB.run_ok hC14 (List.forall_mem_nil _) rC1427
theorem pC1428 : scC14.TieOK qC1428 := PB.run_ok hC14 (List.forall_mem_nil _) rC1428
theorem pC1429 : scC14.TieOK qC1429 := PB.run_ok hC14 (List.forall_mem_nil _) rC1429
theorem pC1430 : scC14.TieOK qC1430 := PB.run_ok hC14 (List.forall_mem_nil _) rC1430
theorem pC1431 : scC14.TieOK qC1431 := PB.run_ok hC14 (List.forall_mem_nil _) rC1431
theorem pC1432 : scC14.TieOK qC1432 := PB.run_ok hC14 (List.forall_mem_nil _) rC1432
theorem pC1433 : scC14.TieOK qC1433 := PB.run_ok hC14 (List.forall_mem_nil _) rC1433
theorem pC1434 : scC14.TieOK qC1434 := PB.run_ok hC14 (List.forall_mem_nil _) rC1434
theorem pC1435 : scC14.TieOK qC1435 := PB.run_ok hC14 (List.forall_mem_cons.2 ⟨pC1432, List.forall_mem_cons.2 ⟨pC1433, List.forall_mem_cons.2 ⟨pC1434, List.forall_mem_nil _⟩⟩⟩) rC1435
theorem pC1436 : scC14.TieOK qC1436 := PB.run_ok hC14 (List.forall_mem_nil _) rC1436
theorem pC1437 : scC14.TieOK qC1437 := PB.run_ok hC14 (List.forall_mem_nil _) rC1437
theorem pC1438 : scC14.TieOK qC1438 := PB.run_ok hC14 (List.forall_mem_nil _) rC1438
theorem pC1439 : scC14.TieOK qC1439 := PB.run_ok hC14 (List.forall_mem_nil _) rC1439
theorem pC1440 : scC14.TieOK qC1440 := PB.run_ok hC14 (List.forall_mem_nil _) rC1440
theorem pC1441 : scC14.TieOK qC1441 := PB.run_ok hC14 (List.forall_mem_nil _) rC1441
theorem pC1442 : scC14.TieOK qC1442 := PB.run_ok hC14 (List.forall_mem_nil _) rC1442
theorem pC1443 : scC14.TieOK qC1443 := PB.run_ok hC14 (List.forall_mem_nil _) rC1443
theorem pC1444 : scC14.TieOK qC1444 := PB.run_ok hC14 (List.forall_mem_nil _) rC1444
theorem pC1445 : scC14.TieOK qC1445 := PB.run_ok hC14 (List.forall_mem_nil _) rC1445
theorem pC1446 : scC14.TieOK qC1446 := PB.run_ok hC14 (List.forall_mem_nil _) rC1446
theorem pC1447 : scC14.TieOK qC1447 := PB.run_ok hC14 (List.forall_mem_nil _) rC1447
theorem pC1448 : scC14.TieOK qC1448 := PB.run_ok hC14 (List.forall_mem_nil _) rC1448
theorem pC1449 : scC14.TieOK qC1449 := PB.run_ok hC14 (List.forall_mem_nil _) rC1449
theorem pC1450 : scC14.TieOK qC1450 := PB.run_ok hC14 (List.forall_mem_nil _) rC1450
theorem pC1451 : scC14.TieOK qC1451 := PB.run_ok hC14 (List.forall_mem_nil _) rC1451
theorem pC1452 : scC14.TieOK qC1452 := PB.run_ok hC14 (List.forall_mem_nil _) rC1452
theorem pC1453 : scC14.TieOK qC1453 := PB.run_ok hC14 (List.forall_mem_nil _) rC1453
theorem pC1454 : scC14.TieOK qC1454 := PB.run_ok hC14 (List.forall_mem_nil _) rC1454
theorem pC1455 : scC14.TieOK qC1455 := PB.run_ok hC14 (List.forall_mem_nil _) rC1455
theorem pC1456 : scC14.TieOK qC1456 := PB.run_ok hC14 (List.forall_mem_nil _) rC1456
theorem pC1457 : scC14.TieOK qC1457 := PB.run_ok hC14 (List.forall_mem_nil _) rC1457
theorem pC1458 : scC14.TieOK qC1458 := PB.run_ok hC14 (List.forall_mem_nil _) rC1458
theorem pC1459 : scC14.TieOK qC1459 := PB.run_ok hC14 (List.forall_mem_nil _) rC1459
theorem pC1460 : scC14.TieOK qC1460 := PB.run_ok hC14 (List.forall_mem_nil _) rC1460
theorem pC1461 : scC14.TieOK qC1461 := PB.run_ok hC14 (List.forall_mem_nil _) rC1461
theorem pC1462 : scC14.TieOK qC1462 := PB.run_ok hC14 (List.forall_mem_nil _) rC1462
theorem pC1463 : scC14.TieOK qC1463 := PB.run_ok hC14 (List.forall_mem_nil _) rC1463
theorem pC1464 : scC14.TieOK qC1464 := PB.run_ok hC14 (List.forall_mem_nil _) rC1464
theorem pC1465 : scC14.TieOK qC1465 := PB.run_ok hC14 (List.forall_mem_nil _) rC1465
theorem pC1466 : scC14.TieOK qC1466 := PB.run_ok hC14 (List.forall_mem_nil _) rC1466
theorem pC1467 : scC14.TieOK qC1467 := PB.run_ok hC14 (List.forall_mem_nil _) rC1467
theorem pC1468 : scC14.TieOK qC1468 := PB.run_ok hC14 (List.forall_mem_nil _) rC1468
theorem pC1469 : scC14.TieOK qC1469 := PB.run_ok hC14 (List.forall_mem_nil _) rC1469
theorem pC1470 : scC14.TieOK qC1470 := PB.run_ok hC14 (List.forall_mem_nil _) rC1470
theorem pC1471 : scC14.TieOK qC1471 := PB.run_ok hC14 (List.forall_mem_nil _) rC1471
theorem pC1472 : scC14.TieOK qC1472 := PB.run_ok hC14 (List.forall_mem_nil _) rC1472
theorem pC1473 : scC14.TieOK qC1473 := PB.run_ok hC14 (List.forall_mem_nil _) rC1473
theorem pC1474 : scC14.TieOK qC1474 := PB.run_ok hC14 (List.forall_mem_nil _) rC1474
theorem pC1475 : scC14.TieOK qC1475 := PB.run_ok hC14 (List.forall_mem_nil _) rC1475
theorem pC1476 : scC14.TieOK qC1476 := PB.run_ok hC14 (List.forall_mem_nil _) rC1476
theorem pC1477 : scC14.TieOK qC1477 := PB.run_ok hC14 (List.forall_mem_nil _) rC1477
theorem pC1478 : scC14.TieOK qC1478 := PB.run_ok hC14 (List.forall_mem_nil _) rC1478
theorem pC1479 : scC14.TieOK qC1479 := PB.run_ok hC14 (List.forall_mem_nil _) rC1479
theorem pC1480 : scC14.TieOK qC1480 := PB.run_ok hC14 (List.forall_mem_nil _) rC1480
theorem pC1481 : scC14.TieOK qC1481 := PB.run_ok hC14 (List.forall_mem_nil _) rC1481
theorem pC1482 : scC14.TieOK qC1482 := PB.run_ok hC14 (List.forall_mem_nil _) rC1482
theorem pC1483 : scC14.TieOK qC1483 := PB.run_ok hC14 (List.forall_mem_nil _) rC1483
theorem pC1484 : scC14.TieOK qC1484 := PB.run_ok hC14 (List.forall_mem_nil _) rC1484
theorem pC1485 : scC14.TieOK qC1485 := PB.run_ok hC14 (List.forall_mem_nil _) rC1485
theorem pC1486 : scC14.TieOK qC1486 := PB.run_ok hC14 (List.forall_mem_nil _) rC1486
theorem pC1487 : scC14.TieOK qC1487 := PB.run_ok hC14 (List.forall_mem_nil _) rC1487
theorem pC1488 : scC14.TieOK qC1488 := PB.run_ok hC14 (List.forall_mem_nil _) rC1488
theorem pC1489 : scC14.TieOK qC1489 := PB.run_ok hC14 (List.forall_mem_nil _) rC1489
theorem pC1490 : scC14.TieOK qC1490 := PB.run_ok hC14 (List.forall_mem_nil _) rC1490
theorem pC1491 : scC14.TieOK qC1491 := PB.run_ok hC14 (List.forall_mem_nil _) rC1491
theorem pC1492 : scC14.TieOK qC1492 := PB.run_ok hC14 (List.forall_mem_nil _) rC1492
theorem pC1493 : scC14.TieOK qC1493 := PB.run_ok hC14 (List.forall_mem_nil _) rC1493
theorem pC1494 : scC14.TieOK qC1494 := PB.run_ok hC14 (List.forall_mem_nil _) rC1494
theorem pC1495 : scC14.TieOK qC1495 := PB.run_ok hC14 (List.forall_mem_nil _) rC1495
theorem pC1496 : scC14.TieOK qC1496 := PB.run_ok hC14 (List.forall_mem_nil _) rC1496
theorem pC1497 : scC14.TieOK qC1497 := PB.run_ok hC14 (List.forall_mem_nil _) rC1497
theorem pC1498 : scC14.TieOK qC1498 := PB.run_ok hC14 (List.forall_mem_nil _) rC1498
theorem pC1499 : scC14.TieOK qC1499 := PB.run_ok hC14 (List.forall_mem_nil _) rC1499
theorem pC14100 : scC14.TieOK qC14100 := PB.run_ok hC14 (List.forall_mem_nil _) rC14100
theorem pC14101 : scC14.TieOK qC14101 := PB.run_ok hC14 (List.forall_mem_nil _) rC14101
theorem pC14102 : scC14.TieOK qC14102 := PB.run_ok hC14 (List.forall_mem_nil _) rC14102
theorem pC14103 : scC14.TieOK qC14103 := PB.run_ok hC14 (List.forall_mem_nil _) rC14103
theorem pC14104 : scC14.TieOK qC14104 := PB.run_ok hC14 (List.forall_mem_nil _) rC14104
theorem pC14105 : scC14.TieOK qC14105 := PB.run_ok hC14 (List.forall_mem_nil _) rC14105
theorem pC14106 : scC14.TieOK qC14106 := PB.run_ok hC14 (List.forall_mem_nil _) rC14106
theorem pC14107 : scC14.TieOK qC14107 := PB.run_ok hC14 (List.forall_mem_nil _) rC14107
theorem pC14108 : scC14.TieOK qC14108 := PB.run_ok hC14 (List.forall_mem_nil _) rC14108
theorem pC14109 : scC14.TieOK qC14109 := PB.run_ok hC14 (List.forall_mem_nil _) rC14109
theorem pC14110 : scC14.TieOK qC14110 := PB.run_ok hC14 (List.forall_mem_nil _) rC14110
theorem pC14111 : scC14.TieOK qC14111 := PB.run_ok hC14 (List.forall_mem_nil _) rC14111
theorem pC14112 : scC14.TieOK qC14112 := PB.run_ok hC14 (List.forall_mem_nil _) rC14112
theorem pC14113 : scC14.TieOK qC14113 := PB.run_ok hC14 (List.forall_mem_nil _) rC14113
theorem pC14114 : scC14.TieOK qC14114 := PB.run_ok hC14 (List.forall_mem_cons.2 ⟨pC14112, List.forall_mem_cons.2 ⟨pC14113, List.forall_mem_nil _⟩⟩) rC14114
theorem pC14115 : scC14.TieOK qC14115 := PB.run_ok hC14 (List.forall_mem_nil _) rC14115
theorem pC14116 : scC14.TieOK qC14116 := PB.run_ok hC14 (List.forall_mem_nil _) rC14116
theorem pC14117 : scC14.TieOK qC14117 := PB.run_ok hC14 (List.forall_mem_nil _) rC14117
theorem pC14118 : scC14.TieOK qC14118 := PB.run_ok hC14 (List.forall_mem_nil _) rC14118
theorem pC14119 : scC14.TieOK qC14119 := PB.run_ok hC14 (List.forall_mem_nil _) rC14119
theorem kC140 : scC14.Cl nC140 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_nil _) cC140
theorem kC141 : scC14.Cl nC141 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_nil _) cC141
theorem kC142 : scC14.Cl nC142 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC141, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC142
theorem kC143 : scC14.Cl nC143 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC140, List.forall_mem_cons.2 ⟨kC142, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC143
theorem kC144 : scC14.Cl nC144 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_nil _) cC144
theorem kC145 : scC14.Cl nC145 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC140, List.forall_mem_nil _⟩) cC145
theorem kC146 : scC14.Cl nC146 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC145, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC146
theorem kC147 : scC14.Cl nC147 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC141, List.forall_mem_nil _⟩) cC147
theorem kC148 : scC14.Cl nC148 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC147, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC148
theorem kC149 : scC14.Cl nC149 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC142, List.forall_mem_nil _⟩) cC149
theorem kC1410 : scC14.Cl nC1410 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC143, List.forall_mem_cons.2 ⟨kC144, List.forall_mem_cons.2 ⟨kC146, List.forall_mem_cons.2 ⟨kC148, List.forall_mem_cons.2 ⟨kC149, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC143, List.forall_mem_cons.2 ⟨pC144, List.forall_mem_cons.2 ⟨pC146, List.forall_mem_cons.2 ⟨pC147, List.forall_mem_nil _⟩⟩⟩⟩) cC1410
theorem kC1411 : scC14.Cl nC1411 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC148, List.forall_mem_cons.2 ⟨pC149, List.forall_mem_cons.2 ⟨pC1410, List.forall_mem_cons.2 ⟨pC1411, List.forall_mem_cons.2 ⟨pC1412, List.forall_mem_cons.2 ⟨pC1413, List.forall_mem_cons.2 ⟨pC1415, List.forall_mem_cons.2 ⟨pC1416, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1411
theorem kC1412 : scC14.Cl nC1412 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1412
theorem kC1413 : scC14.Cl nC1413 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1431, List.forall_mem_nil _⟩) cC1413
theorem kC1414 : scC14.Cl nC1414 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1412, List.forall_mem_cons.2 ⟨kC1413, List.forall_mem_nil _⟩⟩) (List.forall_mem_cons.2 ⟨pC1426, List.forall_mem_cons.2 ⟨pC1427, List.forall_mem_cons.2 ⟨pC1428, List.forall_mem_cons.2 ⟨pC1429, List.forall_mem_cons.2 ⟨pC1430, List.forall_mem_cons.2 ⟨pC1435, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC1414
theorem kC1415 : scC14.Cl nC1415 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1415
theorem kC1416 : scC14.Cl nC1416 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1415, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1436, List.forall_mem_cons.2 ⟨pC1437, List.forall_mem_cons.2 ⟨pC1438, List.forall_mem_cons.2 ⟨pC1439, List.forall_mem_cons.2 ⟨pC1440, List.forall_mem_cons.2 ⟨pC1441, List.forall_mem_cons.2 ⟨pC1442, List.forall_mem_cons.2 ⟨pC1443, List.forall_mem_cons.2 ⟨pC1444, List.forall_mem_cons.2 ⟨pC1445, List.forall_mem_cons.2 ⟨pC1446, List.forall_mem_cons.2 ⟨pC1447, List.forall_mem_cons.2 ⟨pC1448, List.forall_mem_cons.2 ⟨pC1449, List.forall_mem_cons.2 ⟨pC1450, List.forall_mem_cons.2 ⟨pC1451, List.forall_mem_cons.2 ⟨pC1452, List.forall_mem_cons.2 ⟨pC1453, List.forall_mem_cons.2 ⟨pC1454, List.forall_mem_cons.2 ⟨pC1455, List.forall_mem_cons.2 ⟨pC1456, List.forall_mem_cons.2 ⟨pC1457, List.forall_mem_cons.2 ⟨pC1458, List.forall_mem_cons.2 ⟨pC1459, List.forall_mem_cons.2 ⟨pC1460, List.forall_mem_cons.2 ⟨pC1461, List.forall_mem_cons.2 ⟨pC1462, List.forall_mem_cons.2 ⟨pC1463, List.forall_mem_cons.2 ⟨pC1464, List.forall_mem_cons.2 ⟨pC1465, List.forall_mem_cons.2 ⟨pC1466, List.forall_mem_cons.2 ⟨pC1467, List.forall_mem_cons.2 ⟨pC1468, List.forall_mem_cons.2 ⟨pC1469, List.forall_mem_cons.2 ⟨pC1470, List.forall_mem_cons.2 ⟨pC1471, List.forall_mem_cons.2 ⟨pC1472, List.forall_mem_cons.2 ⟨pC1473, List.forall_mem_cons.2 ⟨pC1474, List.forall_mem_cons.2 ⟨pC1475, List.forall_mem_cons.2 ⟨pC1476, List.forall_mem_cons.2 ⟨pC1477, List.forall_mem_cons.2 ⟨pC1478, List.forall_mem_cons.2 ⟨pC1479, List.forall_mem_cons.2 ⟨pC1480, List.forall_mem_cons.2 ⟨pC1481, List.forall_mem_cons.2 ⟨pC1482, List.forall_mem_cons.2 ⟨pC1483, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1416
theorem kC1417 : scC14.Cl (root true 36) := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1410, List.forall_mem_cons.2 ⟨kC1411, List.forall_mem_cons.2 ⟨kC1414, List.forall_mem_cons.2 ⟨kC1416, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC1417, List.forall_mem_cons.2 ⟨pC1418, List.forall_mem_cons.2 ⟨pC1419, List.forall_mem_cons.2 ⟨pC1420, List.forall_mem_cons.2 ⟨pC1421, List.forall_mem_cons.2 ⟨pC1422, List.forall_mem_cons.2 ⟨pC1423, List.forall_mem_cons.2 ⟨pC1424, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩) cC1417
theorem kC1418 : scC14.Cl nC1418 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1484, List.forall_mem_cons.2 ⟨pC1485, List.forall_mem_cons.2 ⟨pC1486, List.forall_mem_cons.2 ⟨pC1487, List.forall_mem_nil _⟩⟩⟩⟩) cC1418
theorem kC1419 : scC14.Cl nC1419 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1418, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1488, List.forall_mem_cons.2 ⟨pC1489, List.forall_mem_cons.2 ⟨pC1490, List.forall_mem_cons.2 ⟨pC1491, List.forall_mem_cons.2 ⟨pC1492, List.forall_mem_cons.2 ⟨pC1493, List.forall_mem_cons.2 ⟨pC1494, List.forall_mem_cons.2 ⟨pC1495, List.forall_mem_cons.2 ⟨pC1496, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1419
theorem kC1420 : scC14.Cl nC1420 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_nil _) cC1420
theorem kC1421 : scC14.Cl nC1421 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1420, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1497, List.forall_mem_cons.2 ⟨pC1498, List.forall_mem_cons.2 ⟨pC1499, List.forall_mem_cons.2 ⟨pC14100, List.forall_mem_cons.2 ⟨pC14101, List.forall_mem_cons.2 ⟨pC14102, List.forall_mem_cons.2 ⟨pC14103, List.forall_mem_cons.2 ⟨pC14104, List.forall_mem_cons.2 ⟨pC14105, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1421
theorem kC1422 : scC14.Cl nC1422 := SB.run_ok hC14 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC14108, List.forall_mem_cons.2 ⟨pC14109, List.forall_mem_cons.2 ⟨pC14110, List.forall_mem_cons.2 ⟨pC14111, List.forall_mem_cons.2 ⟨pC14114, List.forall_mem_cons.2 ⟨pC14115, List.forall_mem_cons.2 ⟨pC14116, List.forall_mem_cons.2 ⟨pC14117, List.forall_mem_cons.2 ⟨pC14118, List.forall_mem_cons.2 ⟨pC14119, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC1422
theorem kC1423 : scC14.Cl nC1423 := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1419, List.forall_mem_cons.2 ⟨kC1421, List.forall_mem_cons.2 ⟨kC1422, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC14106, List.forall_mem_cons.2 ⟨pC14107, List.forall_mem_nil _⟩⟩) cC1423
theorem kC1424 : scC14.Cl (root false 36) := SB.run_ok hC14 (List.forall_mem_cons.2 ⟨kC1423, List.forall_mem_nil _⟩) (List.forall_mem_nil _) cC1424

/-- **Box C14.** -/
theorem boxC14 : BoxOK 436506116227 438155383669 0 :=
  runsC14.box (C := scC14) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC14.top 22253 36 184 = true by decide +kernel) kC1417 kC1424

end AK
