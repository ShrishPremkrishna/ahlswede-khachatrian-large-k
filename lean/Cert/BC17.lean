import AK.Boxes
import Cert.RC170
import Cert.RC171
import Cert.RC172
import Cert.RC173
import Cert.RC174
import Cert.RC175
import Cert.TC171
import Cert.TC172

/-! # Box C17: biases from 0.4050000 to 0.4100000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC17 : RunsG tabC17 21372 bdC17 brC17 10 where
  half := halfC17
  bd := bdcC17
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC17⟩
  small := smallC17
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC171⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC172⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC173⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC174⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC175⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC176⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC177⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC178⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC179⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1710⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1711⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1712⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1713⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1714⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1715⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1716⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1717⟩
    exact ⟨170, 4, by omega, by omega, rowsC1718⟩
  len := lenC17
  cant := cantC17
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC17⟩
  fits := fitsC17
  pos := posC17

theorem hC17 : nth scC17.h 0 = 0 := by decide +kernel

theorem pC170 : scC17.TieOK qC170 := PB.run_ok hC17 (List.forall_mem_nil _) rC170
theorem pC171 : scC17.TieOK qC171 := PB.run_ok hC17 (List.forall_mem_nil _) rC171
theorem pC172 : scC17.TieOK qC172 := PB.run_ok hC17 (List.forall_mem_nil _) rC172
theorem pC173 : scC17.TieOK qC173 := PB.run_ok hC17 (List.forall_mem_nil _) rC173
theorem pC174 : scC17.TieOK qC174 := PB.run_ok hC17 (List.forall_mem_nil _) rC174
theorem pC175 : scC17.TieOK qC175 := PB.run_ok hC17 (List.forall_mem_nil _) rC175
theorem pC176 : scC17.TieOK qC176 := PB.run_ok hC17 (List.forall_mem_nil _) rC176
theorem pC177 : scC17.TieOK qC177 := PB.run_ok hC17 (List.forall_mem_cons.2 ⟨pC176, List.forall_mem_nil _⟩) rC177
theorem pC178 : scC17.TieOK qC178 := PB.run_ok hC17 (List.forall_mem_nil _) rC178
theorem pC179 : scC17.TieOK qC179 := PB.run_ok hC17 (List.forall_mem_nil _) rC179
theorem pC1710 : scC17.TieOK qC1710 := PB.run_ok hC17 (List.forall_mem_nil _) rC1710
theorem pC1711 : scC17.TieOK qC1711 := PB.run_ok hC17 (List.forall_mem_nil _) rC1711
theorem pC1712 : scC17.TieOK qC1712 := PB.run_ok hC17 (List.forall_mem_nil _) rC1712
theorem pC1713 : scC17.TieOK qC1713 := PB.run_ok hC17 (List.forall_mem_cons.2 ⟨pC1712, List.forall_mem_nil _⟩) rC1713
theorem pC1714 : scC17.TieOK qC1714 := PB.run_ok hC17 (List.forall_mem_nil _) rC1714
theorem pC1715 : scC17.TieOK qC1715 := PB.run_ok hC17 (List.forall_mem_nil _) rC1715
theorem pC1716 : scC17.TieOK qC1716 := PB.run_ok hC17 (List.forall_mem_nil _) rC1716
theorem pC1717 : scC17.TieOK qC1717 := PB.run_ok hC17 (List.forall_mem_nil _) rC1717
theorem pC1718 : scC17.TieOK qC1718 := PB.run_ok hC17 (List.forall_mem_nil _) rC1718
theorem pC1719 : scC17.TieOK qC1719 := PB.run_ok hC17 (List.forall_mem_nil _) rC1719
theorem pC1720 : scC17.TieOK qC1720 := PB.run_ok hC17 (List.forall_mem_nil _) rC1720
theorem pC1721 : scC17.TieOK qC1721 := PB.run_ok hC17 (List.forall_mem_nil _) rC1721
theorem pC1722 : scC17.TieOK qC1722 := PB.run_ok hC17 (List.forall_mem_nil _) rC1722
theorem pC1723 : scC17.TieOK qC1723 := PB.run_ok hC17 (List.forall_mem_cons.2 ⟨pC1720, List.forall_mem_cons.2 ⟨pC1721, List.forall_mem_cons.2 ⟨pC1722, List.forall_mem_nil _⟩⟩⟩) rC1723
theorem pC1724 : scC17.TieOK qC1724 := PB.run_ok hC17 (List.forall_mem_nil _) rC1724
theorem pC1725 : scC17.TieOK qC1725 := PB.run_ok hC17 (List.forall_mem_nil _) rC1725
theorem pC1726 : scC17.TieOK qC1726 := PB.run_ok hC17 (List.forall_mem_nil _) rC1726
theorem pC1727 : scC17.TieOK qC1727 := PB.run_ok hC17 (List.forall_mem_nil _) rC1727
theorem pC1728 : scC17.TieOK qC1728 := PB.run_ok hC17 (List.forall_mem_nil _) rC1728
theorem pC1729 : scC17.TieOK qC1729 := PB.run_ok hC17 (List.forall_mem_nil _) rC1729
theorem pC1730 : scC17.TieOK qC1730 := PB.run_ok hC17 (List.forall_mem_nil _) rC1730
theorem pC1731 : scC17.TieOK qC1731 := PB.run_ok hC17 (List.forall_mem_nil _) rC1731
theorem pC1732 : scC17.TieOK qC1732 := PB.run_ok hC17 (List.forall_mem_nil _) rC1732
theorem pC1733 : scC17.TieOK qC1733 := PB.run_ok hC17 (List.forall_mem_nil _) rC1733
theorem pC1734 : scC17.TieOK qC1734 := PB.run_ok hC17 (List.forall_mem_nil _) rC1734
theorem pC1735 : scC17.TieOK qC1735 := PB.run_ok hC17 (List.forall_mem_nil _) rC1735
theorem pC1736 : scC17.TieOK qC1736 := PB.run_ok hC17 (List.forall_mem_nil _) rC1736
theorem pC1737 : scC17.TieOK qC1737 := PB.run_ok hC17 (List.forall_mem_nil _) rC1737
theorem pC1738 : scC17.TieOK qC1738 := PB.run_ok hC17 (List.forall_mem_nil _) rC1738
theorem pC1739 : scC17.TieOK qC1739 := PB.run_ok hC17 (List.forall_mem_nil _) rC1739
theorem pC1740 : scC17.TieOK qC1740 := PB.run_ok hC17 (List.forall_mem_nil _) rC1740
theorem pC1741 : scC17.TieOK qC1741 := PB.run_ok hC17 (List.forall_mem_nil _) rC1741
theorem pC1742 : scC17.TieOK qC1742 := PB.run_ok hC17 (List.forall_mem_nil _) rC1742
theorem pC1743 : scC17.TieOK qC1743 := PB.run_ok hC17 (List.forall_mem_nil _) rC1743
theorem pC1744 : scC17.TieOK qC1744 := PB.run_ok hC17 (List.forall_mem_nil _) rC1744
theorem pC1745 : scC17.TieOK qC1745 := PB.run_ok hC17 (List.forall_mem_nil _) rC1745
theorem pC1746 : scC17.TieOK qC1746 := PB.run_ok hC17 (List.forall_mem_nil _) rC1746
theorem pC1747 : scC17.TieOK qC1747 := PB.run_ok hC17 (List.forall_mem_nil _) rC1747
theorem pC1748 : scC17.TieOK qC1748 := PB.run_ok hC17 (List.forall_mem_nil _) rC1748
theorem pC1749 : scC17.TieOK qC1749 := PB.run_ok hC17 (List.forall_mem_nil _) rC1749
theorem pC1750 : scC17.TieOK qC1750 := PB.run_ok hC17 (List.forall_mem_nil _) rC1750
theorem pC1751 : scC17.TieOK qC1751 := PB.run_ok hC17 (List.forall_mem_nil _) rC1751
theorem pC1752 : scC17.TieOK qC1752 := PB.run_ok hC17 (List.forall_mem_nil _) rC1752
theorem pC1753 : scC17.TieOK qC1753 := PB.run_ok hC17 (List.forall_mem_nil _) rC1753
theorem pC1754 : scC17.TieOK qC1754 := PB.run_ok hC17 (List.forall_mem_nil _) rC1754
theorem pC1755 : scC17.TieOK qC1755 := PB.run_ok hC17 (List.forall_mem_nil _) rC1755
theorem pC1756 : scC17.TieOK qC1756 := PB.run_ok hC17 (List.forall_mem_nil _) rC1756
theorem pC1757 : scC17.TieOK qC1757 := PB.run_ok hC17 (List.forall_mem_nil _) rC1757
theorem pC1758 : scC17.TieOK qC1758 := PB.run_ok hC17 (List.forall_mem_nil _) rC1758
theorem pC1759 : scC17.TieOK qC1759 := PB.run_ok hC17 (List.forall_mem_nil _) rC1759
theorem pC1760 : scC17.TieOK qC1760 := PB.run_ok hC17 (List.forall_mem_nil _) rC1760
theorem pC1761 : scC17.TieOK qC1761 := PB.run_ok hC17 (List.forall_mem_nil _) rC1761
theorem pC1762 : scC17.TieOK qC1762 := PB.run_ok hC17 (List.forall_mem_nil _) rC1762
theorem pC1763 : scC17.TieOK qC1763 := PB.run_ok hC17 (List.forall_mem_nil _) rC1763
theorem pC1764 : scC17.TieOK qC1764 := PB.run_ok hC17 (List.forall_mem_nil _) rC1764
theorem pC1765 : scC17.TieOK qC1765 := PB.run_ok hC17 (List.forall_mem_nil _) rC1765
theorem pC1766 : scC17.TieOK qC1766 := PB.run_ok hC17 (List.forall_mem_nil _) rC1766
theorem pC1767 : scC17.TieOK qC1767 := PB.run_ok hC17 (List.forall_mem_nil _) rC1767
theorem pC1768 : scC17.TieOK qC1768 := PB.run_ok hC17 (List.forall_mem_nil _) rC1768
theorem pC1769 : scC17.TieOK qC1769 := PB.run_ok hC17 (List.forall_mem_nil _) rC1769
theorem pC1770 : scC17.TieOK qC1770 := PB.run_ok hC17 (List.forall_mem_nil _) rC1770
theorem pC1771 : scC17.TieOK qC1771 := PB.run_ok hC17 (List.forall_mem_nil _) rC1771
theorem pC1772 : scC17.TieOK qC1772 := PB.run_ok hC17 (List.forall_mem_nil _) rC1772
theorem pC1773 : scC17.TieOK qC1773 := PB.run_ok hC17 (List.forall_mem_nil _) rC1773
theorem pC1774 : scC17.TieOK qC1774 := PB.run_ok hC17 (List.forall_mem_nil _) rC1774
theorem pC1775 : scC17.TieOK qC1775 := PB.run_ok hC17 (List.forall_mem_nil _) rC1775
theorem pC1776 : scC17.TieOK qC1776 := PB.run_ok hC17 (List.forall_mem_nil _) rC1776
theorem pC1777 : scC17.TieOK qC1777 := PB.run_ok hC17 (List.forall_mem_nil _) rC1777
theorem pC1778 : scC17.TieOK qC1778 := PB.run_ok hC17 (List.forall_mem_nil _) rC1778
theorem pC1779 : scC17.TieOK qC1779 := PB.run_ok hC17 (List.forall_mem_cons.2 ⟨pC1778, List.forall_mem_nil _⟩) rC1779
theorem pC1780 : scC17.TieOK qC1780 := PB.run_ok hC17 (List.forall_mem_nil _) rC1780
theorem pC1781 : scC17.TieOK qC1781 := PB.run_ok hC17 (List.forall_mem_nil _) rC1781
theorem pC1782 : scC17.TieOK qC1782 := PB.run_ok hC17 (List.forall_mem_nil _) rC1782
theorem pC1783 : scC17.TieOK qC1783 := PB.run_ok hC17 (List.forall_mem_nil _) rC1783
theorem pC1784 : scC17.TieOK qC1784 := PB.run_ok hC17 (List.forall_mem_nil _) rC1784
theorem pC1785 : scC17.TieOK qC1785 := PB.run_ok hC17 (List.forall_mem_nil _) rC1785
theorem pC1786 : scC17.TieOK qC1786 := PB.run_ok hC17 (List.forall_mem_cons.2 ⟨pC1785, List.forall_mem_nil _⟩) rC1786
theorem pC1787 : scC17.TieOK qC1787 := PB.run_ok hC17 (List.forall_mem_nil _) rC1787
theorem pC1788 : scC17.TieOK qC1788 := PB.run_ok hC17 (List.forall_mem_nil _) rC1788
theorem pC1789 : scC17.TieOK qC1789 := PB.run_ok hC17 (List.forall_mem_nil _) rC1789
theorem pC1790 : scC17.TieOK qC1790 := PB.run_ok hC17 (List.forall_mem_nil _) rC1790
theorem pC1791 : scC17.TieOK qC1791 := PB.run_ok hC17 (List.forall_mem_cons.2 ⟨pC1790, List.forall_mem_nil _⟩) rC1791
theorem pC1792 : scC17.TieOK qC1792 := PB.run_ok hC17 (List.forall_mem_nil _) rC1792
theorem kC170 : scC17.Cl nC170 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC173, List.forall_mem_cons.2 ⟨pC174, List.forall_mem_cons.2 ⟨pC175, List.forall_mem_cons.2 ⟨pC177, List.forall_mem_cons.2 ⟨pC178, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC170
theorem kC171 : scC17.Cl nC171 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_nil _) cC171
theorem kC172 : scC17.Cl nC172 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_nil _) cC172
theorem kC173 : scC17.Cl nC173 := SB.run_ok hC17 (List.forall_mem_cons.2 ⟨kC171, List.forall_mem_cons.2 ⟨kC172, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC173
theorem kC174 : scC17.Cl nC174 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1717, List.forall_mem_cons.2 ⟨pC1718, List.forall_mem_cons.2 ⟨pC1719, List.forall_mem_cons.2 ⟨pC1723, List.forall_mem_nil _⟩⟩⟩⟩) cC174
theorem kC175 : scC17.Cl nC175 := SB.run_ok hC17 (List.forall_mem_cons.2 ⟨kC174, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC179, List.forall_mem_cons.2 ⟨pC1710, List.forall_mem_cons.2 ⟨pC1711, List.forall_mem_cons.2 ⟨pC1713, List.forall_mem_cons.2 ⟨pC1714, List.forall_mem_cons.2 ⟨pC1715, List.forall_mem_cons.2 ⟨pC1716, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC175
theorem kC176 : scC17.Cl nC176 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1724, List.forall_mem_cons.2 ⟨pC1725, List.forall_mem_cons.2 ⟨pC1726, List.forall_mem_cons.2 ⟨pC1727, List.forall_mem_cons.2 ⟨pC1728, List.forall_mem_cons.2 ⟨pC1729, List.forall_mem_cons.2 ⟨pC1730, List.forall_mem_cons.2 ⟨pC1731, List.forall_mem_cons.2 ⟨pC1732, List.forall_mem_cons.2 ⟨pC1733, List.forall_mem_cons.2 ⟨pC1734, List.forall_mem_cons.2 ⟨pC1735, List.forall_mem_cons.2 ⟨pC1736, List.forall_mem_cons.2 ⟨pC1737, List.forall_mem_cons.2 ⟨pC1738, List.forall_mem_cons.2 ⟨pC1739, List.forall_mem_cons.2 ⟨pC1740, List.forall_mem_cons.2 ⟨pC1741, List.forall_mem_cons.2 ⟨pC1742, List.forall_mem_cons.2 ⟨pC1743, List.forall_mem_cons.2 ⟨pC1744, List.forall_mem_cons.2 ⟨pC1745, List.forall_mem_cons.2 ⟨pC1746, List.forall_mem_cons.2 ⟨pC1747, List.forall_mem_cons.2 ⟨pC1748, List.forall_mem_cons.2 ⟨pC1749, List.forall_mem_cons.2 ⟨pC1750, List.forall_mem_cons.2 ⟨pC1751, List.forall_mem_cons.2 ⟨pC1752, List.forall_mem_cons.2 ⟨pC1753, List.forall_mem_cons.2 ⟨pC1754, List.forall_mem_cons.2 ⟨pC1755, List.forall_mem_cons.2 ⟨pC1756, List.forall_mem_cons.2 ⟨pC1757, List.forall_mem_cons.2 ⟨pC1758, List.forall_mem_cons.2 ⟨pC1759, List.forall_mem_cons.2 ⟨pC1760, List.forall_mem_cons.2 ⟨pC1761, List.forall_mem_cons.2 ⟨pC1762, List.forall_mem_cons.2 ⟨pC1763, List.forall_mem_cons.2 ⟨pC1764, List.forall_mem_cons.2 ⟨pC1765, List.forall_mem_cons.2 ⟨pC1766, List.forall_mem_cons.2 ⟨pC1767, List.forall_mem_cons.2 ⟨pC1768, List.forall_mem_cons.2 ⟨pC1769, List.forall_mem_cons.2 ⟨pC1770, List.forall_mem_cons.2 ⟨pC1771, List.forall_mem_cons.2 ⟨pC1772, List.forall_mem_cons.2 ⟨pC1773, List.forall_mem_cons.2 ⟨pC1774, List.forall_mem_cons.2 ⟨pC1775, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC176
theorem kC177 : scC17.Cl (root true 36) := SB.run_ok hC17 (List.forall_mem_cons.2 ⟨kC170, List.forall_mem_cons.2 ⟨kC173, List.forall_mem_cons.2 ⟨kC175, List.forall_mem_cons.2 ⟨kC176, List.forall_mem_nil _⟩⟩⟩⟩) (List.forall_mem_cons.2 ⟨pC170, List.forall_mem_cons.2 ⟨pC171, List.forall_mem_cons.2 ⟨pC172, List.forall_mem_nil _⟩⟩⟩) cC177
theorem kC178 : scC17.Cl nC178 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1781, List.forall_mem_cons.2 ⟨pC1782, List.forall_mem_cons.2 ⟨pC1783, List.forall_mem_cons.2 ⟨pC1784, List.forall_mem_cons.2 ⟨pC1786, List.forall_mem_cons.2 ⟨pC1787, List.forall_mem_cons.2 ⟨pC1788, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC178
theorem kC179 : scC17.Cl nC179 := SB.run_ok hC17 (List.forall_mem_cons.2 ⟨kC178, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1789, List.forall_mem_nil _⟩) cC179
theorem kC1710 : scC17.Cl nC1710 := SB.run_ok hC17 (List.forall_mem_cons.2 ⟨kC179, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC1776, List.forall_mem_cons.2 ⟨pC1777, List.forall_mem_cons.2 ⟨pC1779, List.forall_mem_cons.2 ⟨pC1780, List.forall_mem_nil _⟩⟩⟩⟩) cC1710
theorem kC1711 : scC17.Cl nC1711 := SB.run_ok hC17 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1791, List.forall_mem_cons.2 ⟨pC1792, List.forall_mem_nil _⟩⟩) cC1711
theorem kC1712 : scC17.Cl (root false 36) := SB.run_ok hC17 (List.forall_mem_cons.2 ⟨kC1710, List.forall_mem_cons.2 ⟨kC1711, List.forall_mem_nil _⟩⟩) (List.forall_mem_nil _) cC1712

/-- **Box C17.** -/
theorem boxC17 : BoxOK 445302209249 450799767389 2 :=
  runsC17.box (C := scC17) (x := 450799767389) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC17.top 21372 36 138 = true by decide +kernel) kC177 kC1712

end AK
