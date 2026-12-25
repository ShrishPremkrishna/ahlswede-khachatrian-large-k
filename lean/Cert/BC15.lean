import AK.Boxes
import Cert.RC150
import Cert.RC151
import Cert.RC152
import Cert.RC153
import Cert.RC154
import Cert.RC155
import Cert.TC151
import Cert.TC152

/-! # Box C15: biases from 0.3985000 to 0.4000000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC15 : RunsG tabC15 22083 bdC15 brC15 10 where
  half := halfC15
  bd := bdcC15
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC15⟩
  small := smallC15
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC151⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC152⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC153⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC154⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC155⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC156⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC157⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC158⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC159⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1510⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1511⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1512⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1513⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1514⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1515⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1516⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1517⟩
    exact ⟨170, 4, by omega, by omega, rowsC1518⟩
  len := lenC15
  cant := cantC15
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC15⟩
  fits := fitsC15
  pos := posC15

theorem hC15 : nth scC15.h 0 = 0 := by decide +kernel

theorem pC150 : scC15.TieOK qC150 := PB.run_ok hC15 (List.forall_mem_nil _) rC150
theorem pC151 : scC15.TieOK qC151 := PB.run_ok hC15 (List.forall_mem_nil _) rC151
theorem pC152 : scC15.TieOK qC152 := PB.run_ok hC15 (List.forall_mem_nil _) rC152
theorem pC153 : scC15.TieOK qC153 := PB.run_ok hC15 (List.forall_mem_nil _) rC153
theorem pC154 : scC15.TieOK qC154 := PB.run_ok hC15 (List.forall_mem_nil _) rC154
theorem pC155 : scC15.TieOK qC155 := PB.run_ok hC15 (List.forall_mem_nil _) rC155
theorem pC156 : scC15.TieOK qC156 := PB.run_ok hC15 (List.forall_mem_nil _) rC156
theorem pC157 : scC15.TieOK qC157 := PB.run_ok hC15 (List.forall_mem_nil _) rC157
theorem pC158 : scC15.TieOK qC158 := PB.run_ok hC15 (List.forall_mem_nil _) rC158
theorem pC159 : scC15.TieOK qC159 := PB.run_ok hC15 (List.forall_mem_nil _) rC159
theorem pC1510 : scC15.TieOK qC1510 := PB.run_ok hC15 (List.forall_mem_nil _) rC1510
theorem pC1511 : scC15.TieOK qC1511 := PB.run_ok hC15 (List.forall_mem_nil _) rC1511
theorem pC1512 : scC15.TieOK qC1512 := PB.run_ok hC15 (List.forall_mem_cons.2 ⟨pC1511, List.forall_mem_nil _⟩) rC1512
theorem pC1513 : scC15.TieOK qC1513 := PB.run_ok hC15 (List.forall_mem_nil _) rC1513
theorem pC1514 : scC15.TieOK qC1514 := PB.run_ok hC15 (List.forall_mem_nil _) rC1514
theorem pC1515 : scC15.TieOK qC1515 := PB.run_ok hC15 (List.forall_mem_nil _) rC1515
theorem pC1516 : scC15.TieOK qC1516 := PB.run_ok hC15 (List.forall_mem_nil _) rC1516
theorem pC1517 : scC15.TieOK qC1517 := PB.run_ok hC15 (List.forall_mem_nil _) rC1517
theorem pC1518 : scC15.TieOK qC1518 := PB.run_ok hC15 (List.forall_mem_nil _) rC1518
theorem pC1519 : scC15.TieOK qC1519 := PB.run_ok hC15 (List.forall_mem_nil _) rC1519
theorem pC1520 : scC15.TieOK qC1520 := PB.run_ok hC15 (List.forall_mem_nil _) rC1520
theorem pC1521 : scC15.TieOK qC1521 := PB.run_ok hC15 (List.forall_mem_cons.2 ⟨pC1520, List.forall_mem_nil _⟩) rC1521
theorem pC1522 : scC15.TieOK qC1522 := PB.run_ok hC15 (List.forall_mem_nil _) rC1522
theorem pC1523 : scC15.TieOK qC1523 := PB.run_ok hC15 (List.forall_mem_nil _) rC1523
theorem pC1524 : scC15.TieOK qC1524 := PB.run_ok hC15 (List.forall_mem_nil _) rC1524
theorem pC1525 : scC15.TieOK qC1525 := PB.run_ok hC15 (List.forall_mem_nil _) rC1525
theorem pC1526 : scC15.TieOK qC1526 := PB.run_ok hC15 (List.forall_mem_nil _) rC1526
theorem pC1527 : scC15.TieOK qC1527 := PB.run_ok hC15 (List.forall_mem_nil _) rC1527
theorem pC1528 : scC15.TieOK qC1528 := PB.run_ok hC15 (List.forall_mem_nil _) rC1528
theorem pC1529 : scC15.TieOK qC1529 := PB.run_ok hC15 (List.forall_mem_nil _) rC1529
theorem pC1530 : scC15.TieOK qC1530 := PB.run_ok hC15 (List.forall_mem_nil _) rC1530
theorem pC1531 : scC15.TieOK qC1531 := PB.run_ok hC15 (List.forall_mem_nil _) rC1531
theorem pC1532 : scC15.TieOK qC1532 := PB.run_ok hC15 (List.forall_mem_nil _) rC1532
theorem pC1533 : scC15.TieOK qC1533 := PB.run_ok hC15 (List.forall_mem_nil _) rC1533
theorem pC1534 : scC15.TieOK qC1534 := PB.run_ok hC15 (List.forall_mem_nil _) rC1534
theorem pC1535 : scC15.TieOK qC1535 := PB.run_ok hC15 (List.forall_mem_nil _) rC1535
theorem pC1536 : scC15.TieOK qC1536 := PB.run_ok hC15 (List.forall_mem_nil _) rC1536
theorem pC1537 : scC15.TieOK qC1537 := PB.run_ok hC15 (List.forall_mem_cons.2 ⟨pC1534, List.forall_mem_cons.2 ⟨pC1535, List.forall_mem_cons.2 ⟨pC1536, List.forall_mem_nil _⟩⟩⟩) rC1537
theorem pC1538 : scC15.TieOK qC1538 := PB.run_ok hC15 (List.forall_mem_nil _) rC1538
theorem pC1539 : scC15.TieOK qC1539 := PB.run_ok hC15 (List.forall_mem_nil _) rC1539
theorem pC1540 : scC15.TieOK qC1540 := PB.run_ok hC15 (List.forall_mem_nil _) rC1540
theorem pC1541 : scC15.TieOK qC1541 := PB.run_ok hC15 (List.forall_mem_nil _) rC1541
theorem pC1542 : scC15.TieOK qC1542 := PB.run_ok hC15 (List.forall_mem_nil _) rC1542
theorem pC1543 : scC15.TieOK qC1543 := PB.run_ok hC15 (List.forall_mem_nil _) rC1543
theorem pC1544 : scC15.TieOK qC1544 := PB.run_ok hC15 (List.forall_mem_nil _) rC1544
theorem pC1545 : scC15.TieOK qC1545 := PB.run_ok hC15 (List.forall_mem_nil _) rC1545
theorem pC1546 : scC15.TieOK qC1546 := PB.run_ok hC15 (List.forall_mem_nil _) rC1546
theorem pC1547 : scC15.TieOK qC1547 := PB.run_ok hC15 (List.forall_mem_nil _) rC1547
theorem pC1548 : scC15.TieOK qC1548 := PB.run_ok hC15 (List.forall_mem_nil _) rC1548
theorem pC1549 : scC15.TieOK qC1549 := PB.run_ok hC15 (List.forall_mem_nil _) rC1549
theorem pC1550 : scC15.TieOK qC1550 := PB.run_ok hC15 (List.forall_mem_nil _) rC1550
theorem pC1551 : scC15.TieOK qC1551 := PB.run_ok hC15 (List.forall_mem_nil _) rC1551
theorem pC1552 : scC15.TieOK qC1552 := PB.run_ok hC15 (List.forall_mem_nil _) rC1552
theorem pC1553 : scC15.TieOK qC1553 := PB.run_ok hC15 (List.forall_mem_nil _) rC1553
theorem pC1554 : scC15.TieOK qC1554 := PB.run_ok hC15 (List.forall_mem_nil _) rC1554
theorem pC1555 : scC15.TieOK qC1555 := PB.run_ok hC15 (List.forall_mem_nil _) rC1555
theorem pC1556 : scC15.TieOK qC1556 := PB.run_ok hC15 (List.forall_mem_nil _) rC1556
theorem pC1557 : scC15.TieOK qC1557 := PB.run_ok hC15 (List.forall_mem_nil _) rC1557
theorem pC1558 : scC15.TieOK qC1558 := PB.run_ok hC15 (List.forall_mem_nil _) rC1558
theorem pC1559 : scC15.TieOK qC1559 := PB.run_ok hC15 (List.forall_mem_nil _) rC1559
theorem pC1560 : scC15.TieOK qC1560 := PB.run_ok hC15 (List.forall_mem_nil _) rC1560
theorem pC1561 : scC15.TieOK qC1561 := PB.run_ok hC15 (List.forall_mem_nil _) rC1561
theorem pC1562 : scC15.TieOK qC1562 := PB.run_ok hC15 (List.forall_mem_nil _) rC1562
theorem pC1563 : scC15.TieOK qC1563 := PB.run_ok hC15 (List.forall_mem_nil _) rC1563
theorem pC1564 : scC15.TieOK qC1564 := PB.run_ok hC15 (List.forall_mem_nil _) rC1564
theorem pC1565 : scC15.TieOK qC1565 := PB.run_ok hC15 (List.forall_mem_nil _) rC1565
theorem pC1566 : scC15.TieOK qC1566 := PB.run_ok hC15 (List.forall_mem_nil _) rC1566
theorem pC1567 : scC15.TieOK qC1567 := PB.run_ok hC15 (List.forall_mem_nil _) rC1567
theorem pC1568 : scC15.TieOK qC1568 := PB.run_ok hC15 (List.forall_mem_nil _) rC1568
theorem pC1569 : scC15.TieOK qC1569 := PB.run_ok hC15 (List.forall_mem_nil _) rC1569
theorem pC1570 : scC15.TieOK qC1570 := PB.run_ok hC15 (List.forall_mem_nil _) rC1570
theorem pC1571 : scC15.TieOK qC1571 := PB.run_ok hC15 (List.forall_mem_nil _) rC1571
theorem pC1572 : scC15.TieOK qC1572 := PB.run_ok hC15 (List.forall_mem_nil _) rC1572
theorem pC1573 : scC15.TieOK qC1573 := PB.run_ok hC15 (List.forall_mem_nil _) rC1573
theorem pC1574 : scC15.TieOK qC1574 := PB.run_ok hC15 (List.forall_mem_nil _) rC1574
theorem pC1575 : scC15.TieOK qC1575 := PB.run_ok hC15 (List.forall_mem_nil _) rC1575
theorem pC1576 : scC15.TieOK qC1576 := PB.run_ok hC15 (List.forall_mem_nil _) rC1576
theorem pC1577 : scC15.TieOK qC1577 := PB.run_ok hC15 (List.forall_mem_nil _) rC1577
theorem pC1578 : scC15.TieOK qC1578 := PB.run_ok hC15 (List.forall_mem_nil _) rC1578
theorem pC1579 : scC15.TieOK qC1579 := PB.run_ok hC15 (List.forall_mem_nil _) rC1579
theorem pC1580 : scC15.TieOK qC1580 := PB.run_ok hC15 (List.forall_mem_nil _) rC1580
theorem pC1581 : scC15.TieOK qC1581 := PB.run_ok hC15 (List.forall_mem_nil _) rC1581
theorem pC1582 : scC15.TieOK qC1582 := PB.run_ok hC15 (List.forall_mem_nil _) rC1582
theorem pC1583 : scC15.TieOK qC1583 := PB.run_ok hC15 (List.forall_mem_nil _) rC1583
theorem pC1584 : scC15.TieOK qC1584 := PB.run_ok hC15 (List.forall_mem_nil _) rC1584
theorem pC1585 : scC15.TieOK qC1585 := PB.run_ok hC15 (List.forall_mem_nil _) rC1585
theorem pC1586 : scC15.TieOK qC1586 := PB.run_ok hC15 (List.forall_mem_nil _) rC1586
theorem pC1587 : scC15.TieOK qC1587 := PB.run_ok hC15 (List.forall_mem_nil _) rC1587
theorem pC1588 : scC15.TieOK qC1588 := PB.run_ok hC15 (List.forall_mem_nil _) rC1588
theorem pC1589 : scC15.TieOK qC1589 := PB.run_ok hC15 (List.forall_mem_nil _) rC1589
theorem pC1590 : scC15.TieOK qC1590 := PB.run_ok hC15 (List.forall_mem_nil _) rC1590
theorem pC1591 : scC15.TieOK qC1591 := PB.run_ok hC15 (List.forall_mem_nil _) rC1591
theorem pC1592 : scC15.TieOK qC1592 := PB.run_ok hC15 (List.forall_mem_nil _) rC1592
theorem pC1593 : scC15.TieOK qC1593 := PB.run_ok hC15 (List.forall_mem_nil _) rC1593
theorem pC1594 : scC15.TieOK qC1594 := PB.run_ok hC15 (List.forall_mem_nil _) rC1594
theorem pC1595 : scC15.TieOK qC1595 := PB.run_ok hC15 (List.forall_mem_nil _) rC1595
theorem pC1596 : scC15.TieOK qC1596 := PB.run_ok hC15 (List.forall_mem_nil _) rC1596
theorem pC1597 : scC15.TieOK qC1597 := PB.run_ok hC15 (List.forall_mem_nil _) rC1597
theorem pC1598 : scC15.TieOK qC1598 := PB.run_ok hC15 (List.forall_mem_nil _) rC1598
theorem pC1599 : scC15.TieOK qC1599 := PB.run_ok hC15 (List.forall_mem_nil _) rC1599
theorem pC15100 : scC15.TieOK qC15100 := PB.run_ok hC15 (List.forall_mem_nil _) rC15100
theorem pC15101 : scC15.TieOK qC15101 := PB.run_ok hC15 (List.forall_mem_nil _) rC15101
theorem pC15102 : scC15.TieOK qC15102 := PB.run_ok hC15 (List.forall_mem_nil _) rC15102
theorem pC15103 : scC15.TieOK qC15103 := PB.run_ok hC15 (List.forall_mem_nil _) rC15103
theorem pC15104 : scC15.TieOK qC15104 := PB.run_ok hC15 (List.forall_mem_nil _) rC15104
theorem pC15105 : scC15.TieOK qC15105 := PB.run_ok hC15 (List.forall_mem_nil _) rC15105
theorem pC15106 : scC15.TieOK qC15106 := PB.run_ok hC15 (List.forall_mem_nil _) rC15106
theorem pC15107 : scC15.TieOK qC15107 := PB.run_ok hC15 (List.forall_mem_nil _) rC15107
theorem pC15108 : scC15.TieOK qC15108 := PB.run_ok hC15 (List.forall_mem_nil _) rC15108
theorem pC15109 : scC15.TieOK qC15109 := PB.run_ok hC15 (List.forall_mem_nil _) rC15109
theorem pC15110 : scC15.TieOK qC15110 := PB.run_ok hC15 (List.forall_mem_nil _) rC15110
theorem pC15111 : scC15.TieOK qC15111 := PB.run_ok hC15 (List.forall_mem_nil _) rC15111
theorem pC15112 : scC15.TieOK qC15112 := PB.run_ok hC15 (List.forall_mem_nil _) rC15112
theorem pC15113 : scC15.TieOK qC15113 := PB.run_ok hC15 (List.forall_mem_nil _) rC15113
theorem pC15114 : scC15.TieOK qC15114 := PB.run_ok hC15 (List.forall_mem_nil _) rC15114
theorem pC15115 : scC15.TieOK qC15115 := PB.run_ok hC15 (List.forall_mem_nil _) rC15115
theorem pC15116 : scC15.TieOK qC15116 := PB.run_ok hC15 (List.forall_mem_nil _) rC15116
theorem pC15117 : scC15.TieOK qC15117 := PB.run_ok hC15 (List.forall_mem_nil _) rC15117
theorem pC15118 : scC15.TieOK qC15118 := PB.run_ok hC15 (List.forall_mem_nil _) rC15118
theorem pC15119 : scC15.TieOK qC15119 := PB.run_ok hC15 (List.forall_mem_cons.2 ⟨pC15117, List.forall_mem_cons.2 ⟨pC15118, List.forall_mem_nil _⟩⟩) rC15119
theorem pC15120 : scC15.TieOK qC15120 := PB.run_ok hC15 (List.forall_mem_nil _) rC15120
theorem pC15121 : scC15.TieOK qC15121 := PB.run_ok hC15 (List.forall_mem_nil _) rC15121
theorem pC15122 : scC15.TieOK qC15122 := PB.run_ok hC15 (List.forall_mem_nil _) rC15122
theorem pC15123 : scC15.TieOK qC15123 := PB.run_ok hC15 (List.forall_mem_nil _) rC15123
theorem kC150 : scC15.Cl nC150 := SB.run_ok hC15 (List.forall_mem_nil _) (List.forall_mem_nil _) cC150
theorem kC151 : scC15.Cl nC151 := SB.run_ok hC15 (List.forall_mem_cons.2 ⟨kC150, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC150, List.forall_mem_cons.2 ⟨pC151, List.forall_mem_cons.2 ⟨pC152, List.forall_mem_nil _⟩⟩⟩) cC151
theorem kC152 : scC15.Cl nC152 := SB.run_ok hC15 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC153, List.forall_mem_cons.2 ⟨pC154, List.forall_mem_cons.2 ⟨pC155, List.forall_mem_cons.2 ⟨pC156, List.forall_mem_cons.2 ⟨pC157, List.forall_mem_cons.2 ⟨pC158, List.forall_mem_cons.2 ⟨pC159, List.forall_mem_cons.2 ⟨pC1510, List.forall_mem_cons.2 ⟨pC1512, List.forall_mem_cons.2 ⟨pC1513, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC152
theorem kC153 : scC15.Cl nC153 := SB.run_ok hC15 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1531, List.forall_mem_cons.2 ⟨pC1532, List.forall_mem_cons.2 ⟨pC1533, List.forall_mem_cons.2 ⟨pC1537, List.forall_mem_nil _⟩⟩⟩⟩) cC153
theorem kC154 : scC15.Cl nC154 := SB.run_ok hC15 (List.forall_mem_cons.2 ⟨kC153, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1514, List.forall_mem_cons.2 ⟨pC1515, List.forall_mem_cons.2 ⟨pC1516, List.forall_mem_cons.2 ⟨pC1517, List.forall_mem_cons.2 ⟨pC1518, List.forall_mem_cons.2 ⟨pC1519, List.forall_mem_cons.2 ⟨pC1521, List.forall_mem_cons.2 ⟨pC1522, List.forall_mem_cons.2 ⟨pC1523, List.forall_mem_cons.2 ⟨pC1524, List.forall_mem_cons.2 ⟨pC1525, List.forall_mem_cons.2 ⟨pC1526, List.forall_mem_cons.2 ⟨pC1527, List.forall_mem_cons.2 ⟨pC1528, List.forall_mem_cons.2 ⟨pC1529, List.forall_mem_cons.2 ⟨pC1530, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC154
theorem kC155 : scC15.Cl nC155 := SB.run_ok hC15 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1538, List.forall_mem_cons.2 ⟨pC1539, List.forall_mem_cons.2 ⟨pC1540, List.forall_mem_cons.2 ⟨pC1541, List.forall_mem_cons.2 ⟨pC1542, List.forall_mem_cons.2 ⟨pC1543, List.forall_mem_cons.2 ⟨pC1544, List.forall_mem_cons.2 ⟨pC1545, List.forall_mem_cons.2 ⟨pC1546, List.forall_mem_cons.2 ⟨pC1547, List.forall_mem_cons.2 ⟨pC1548, List.forall_mem_cons.2 ⟨pC1549, List.forall_mem_cons.2 ⟨pC1550, List.forall_mem_cons.2 ⟨pC1551, List.forall_mem_cons.2 ⟨pC1552, List.forall_mem_cons.2 ⟨pC1553, List.forall_mem_cons.2 ⟨pC1554, List.forall_mem_cons.2 ⟨pC1555, List.forall_mem_cons.2 ⟨pC1556, List.forall_mem_cons.2 ⟨pC1557, List.forall_mem_cons.2 ⟨pC1558, List.forall_mem_cons.2 ⟨pC1559, List.forall_mem_cons.2 ⟨pC1560, List.forall_mem_cons.2 ⟨pC1561, List.forall_mem_cons.2 ⟨pC1562, List.forall_mem_cons.2 ⟨pC1563, List.forall_mem_cons.2 ⟨pC1564, List.forall_mem_cons.2 ⟨pC1565, List.forall_mem_cons.2 ⟨pC1566, List.forall_mem_cons.2 ⟨pC1567, List.forall_mem_cons.2 ⟨pC1568, List.forall_mem_cons.2 ⟨pC1569, List.forall_mem_cons.2 ⟨pC1570, List.forall_mem_cons.2 ⟨pC1571, List.forall_mem_cons.2 ⟨pC1572, List.forall_mem_cons.2 ⟨pC1573, List.forall_mem_cons.2 ⟨pC1574, List.forall_mem_cons.2 ⟨pC1575, List.forall_mem_cons.2 ⟨pC1576, List.forall_mem_cons.2 ⟨pC1577, List.forall_mem_cons.2 ⟨pC1578, List.forall_mem_cons.2 ⟨pC1579, List.forall_mem_cons.2 ⟨pC1580, List.forall_mem_cons.2 ⟨pC1581, List.forall_mem_cons.2 ⟨pC1582, List.forall_mem_cons.2 ⟨pC1583, List.forall_mem_cons.2 ⟨pC1584, List.forall_mem_cons.2 ⟨pC1585, List.forall_mem_cons.2 ⟨pC1586, List.forall_mem_cons.2 ⟨pC1587, List.forall_mem_cons.2 ⟨pC1588, List.forall_mem_cons.2 ⟨pC1589, List.forall_mem_cons.2 ⟨pC1590, List.forall_mem_cons.2 ⟨pC1591, List.forall_mem_cons.2 ⟨pC1592, List.forall_mem_cons.2 ⟨pC1593, List.forall_mem_cons.2 ⟨pC1594, List.forall_mem_cons.2 ⟨pC1595, List.forall_mem_cons.2 ⟨pC1596, List.forall_mem_cons.2 ⟨pC1597, List.forall_mem_cons.2 ⟨pC1598, List.forall_mem_cons.2 ⟨pC1599, List.forall_mem_cons.2 ⟨pC15100, List.forall_mem_cons.2 ⟨pC15101, List.forall_mem_cons.2 ⟨pC15102, List.forall_mem_cons.2 ⟨pC15103, List.forall_mem_cons.2 ⟨pC15104, List.forall_mem_cons.2 ⟨pC15105, List.forall_mem_cons.2 ⟨pC15106, List.forall_mem_cons.2 ⟨pC15107, List.forall_mem_cons.2 ⟨pC15108, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC155
theorem kC156 : scC15.Cl (root true 36) := SB.run_ok hC15 (List.forall_mem_cons.2 ⟨kC151, List.forall_mem_cons.2 ⟨kC152, List.forall_mem_cons.2 ⟨kC154, List.forall_mem_cons.2 ⟨kC155, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_nil _) cC156
theorem kC157 : scC15.Cl nC157 := SB.run_ok hC15 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC15113, List.forall_mem_cons.2 ⟨pC15114, List.forall_mem_cons.2 ⟨pC15115, List.forall_mem_cons.2 ⟨pC15116, List.forall_mem_cons.2 ⟨pC15119, List.forall_mem_cons.2 ⟨pC15120, List.forall_mem_cons.2 ⟨pC15121, List.forall_mem_cons.2 ⟨pC15122, List.forall_mem_cons.2 ⟨pC15123, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC157
theorem kC158 : scC15.Cl (root false 36) := SB.run_ok hC15 (List.forall_mem_cons.2 ⟨kC157, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC15109, List.forall_mem_cons.2 ⟨pC15110, List.forall_mem_cons.2 ⟨pC15111, List.forall_mem_cons.2 ⟨pC15112, List.forall_mem_nil _⟩⟩⟩⟩) cC158

/-- **Box C15.** -/
theorem boxC15 : BoxOK 438155383668 439804651111 0 :=
  runsC15.box (C := scC15) (x := 0) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC15.top 22083 36 138 = true by decide +kernel) kC156 kC158

end AK
