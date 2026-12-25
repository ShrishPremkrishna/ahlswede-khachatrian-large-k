import AK.Boxes
import Cert.RC180
import Cert.RC181
import Cert.RC182
import Cert.RC183
import Cert.RC184
import Cert.RC185
import Cert.TC181
import Cert.TC182

/-! # Box C18: biases from 0.4100000 to 0.4125000, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

theorem runsC18 : RunsG tabC18 21945 bdC18 brC18 10 where
  half := halfC18
  bd := bdcC18
  sine := ⟨Or.inr ⟨rfl, rfl⟩, sinerrC18⟩
  small := smallC18
  rows := fun k hk => by
    have hk : k < 174 := hk
    rcases Nat.lt_or_ge k 10 with h | h
    · exact ⟨0, 10, by omega, by omega, rowsC181⟩
    rcases Nat.lt_or_ge k 20 with h | h
    · exact ⟨10, 10, by omega, by omega, rowsC182⟩
    rcases Nat.lt_or_ge k 30 with h | h
    · exact ⟨20, 10, by omega, by omega, rowsC183⟩
    rcases Nat.lt_or_ge k 40 with h | h
    · exact ⟨30, 10, by omega, by omega, rowsC184⟩
    rcases Nat.lt_or_ge k 50 with h | h
    · exact ⟨40, 10, by omega, by omega, rowsC185⟩
    rcases Nat.lt_or_ge k 60 with h | h
    · exact ⟨50, 10, by omega, by omega, rowsC186⟩
    rcases Nat.lt_or_ge k 70 with h | h
    · exact ⟨60, 10, by omega, by omega, rowsC187⟩
    rcases Nat.lt_or_ge k 80 with h | h
    · exact ⟨70, 10, by omega, by omega, rowsC188⟩
    rcases Nat.lt_or_ge k 90 with h | h
    · exact ⟨80, 10, by omega, by omega, rowsC189⟩
    rcases Nat.lt_or_ge k 100 with h | h
    · exact ⟨90, 10, by omega, by omega, rowsC1810⟩
    rcases Nat.lt_or_ge k 110 with h | h
    · exact ⟨100, 10, by omega, by omega, rowsC1811⟩
    rcases Nat.lt_or_ge k 120 with h | h
    · exact ⟨110, 10, by omega, by omega, rowsC1812⟩
    rcases Nat.lt_or_ge k 130 with h | h
    · exact ⟨120, 10, by omega, by omega, rowsC1813⟩
    rcases Nat.lt_or_ge k 140 with h | h
    · exact ⟨130, 10, by omega, by omega, rowsC1814⟩
    rcases Nat.lt_or_ge k 150 with h | h
    · exact ⟨140, 10, by omega, by omega, rowsC1815⟩
    rcases Nat.lt_or_ge k 160 with h | h
    · exact ⟨150, 10, by omega, by omega, rowsC1816⟩
    rcases Nat.lt_or_ge k 170 with h | h
    · exact ⟨160, 10, by omega, by omega, rowsC1817⟩
    exact ⟨170, 4, by omega, by omega, rowsC1818⟩
  len := lenC18
  cant := cantC18
  base := fun j hj => ⟨0, 10, by omega, by omega, baserowsC18⟩
  fits := fitsC18
  pos := posC18

theorem hC18 : nth scC18.h 0 = 0 := by decide +kernel

theorem pC180 : scC18.TieOK qC180 := PB.run_ok hC18 (List.forall_mem_nil _) rC180
theorem pC181 : scC18.TieOK qC181 := PB.run_ok hC18 (List.forall_mem_nil _) rC181
theorem pC182 : scC18.TieOK qC182 := PB.run_ok hC18 (List.forall_mem_nil _) rC182
theorem pC183 : scC18.TieOK qC183 := PB.run_ok hC18 (List.forall_mem_nil _) rC183
theorem pC184 : scC18.TieOK qC184 := PB.run_ok hC18 (List.forall_mem_nil _) rC184
theorem pC185 : scC18.TieOK qC185 := PB.run_ok hC18 (List.forall_mem_nil _) rC185
theorem pC186 : scC18.TieOK qC186 := PB.run_ok hC18 (List.forall_mem_nil _) rC186
theorem pC187 : scC18.TieOK qC187 := PB.run_ok hC18 (List.forall_mem_nil _) rC187
theorem pC188 : scC18.TieOK qC188 := PB.run_ok hC18 (List.forall_mem_nil _) rC188
theorem pC189 : scC18.TieOK qC189 := PB.run_ok hC18 (List.forall_mem_nil _) rC189
theorem pC1810 : scC18.TieOK qC1810 := PB.run_ok hC18 (List.forall_mem_nil _) rC1810
theorem pC1811 : scC18.TieOK qC1811 := PB.run_ok hC18 (List.forall_mem_nil _) rC1811
theorem pC1812 : scC18.TieOK qC1812 := PB.run_ok hC18 (List.forall_mem_nil _) rC1812
theorem pC1813 : scC18.TieOK qC1813 := PB.run_ok hC18 (List.forall_mem_cons.2 ⟨pC1812, List.forall_mem_nil _⟩) rC1813
theorem pC1814 : scC18.TieOK qC1814 := PB.run_ok hC18 (List.forall_mem_nil _) rC1814
theorem pC1815 : scC18.TieOK qC1815 := PB.run_ok hC18 (List.forall_mem_nil _) rC1815
theorem pC1816 : scC18.TieOK qC1816 := PB.run_ok hC18 (List.forall_mem_nil _) rC1816
theorem pC1817 : scC18.TieOK qC1817 := PB.run_ok hC18 (List.forall_mem_nil _) rC1817
theorem pC1818 : scC18.TieOK qC1818 := PB.run_ok hC18 (List.forall_mem_nil _) rC1818
theorem pC1819 : scC18.TieOK qC1819 := PB.run_ok hC18 (List.forall_mem_nil _) rC1819
theorem pC1820 : scC18.TieOK qC1820 := PB.run_ok hC18 (List.forall_mem_nil _) rC1820
theorem pC1821 : scC18.TieOK qC1821 := PB.run_ok hC18 (List.forall_mem_nil _) rC1821
theorem pC1822 : scC18.TieOK qC1822 := PB.run_ok hC18 (List.forall_mem_nil _) rC1822
theorem pC1823 : scC18.TieOK qC1823 := PB.run_ok hC18 (List.forall_mem_nil _) rC1823
theorem pC1824 : scC18.TieOK qC1824 := PB.run_ok hC18 (List.forall_mem_nil _) rC1824
theorem pC1825 : scC18.TieOK qC1825 := PB.run_ok hC18 (List.forall_mem_nil _) rC1825
theorem pC1826 : scC18.TieOK qC1826 := PB.run_ok hC18 (List.forall_mem_nil _) rC1826
theorem pC1827 : scC18.TieOK qC1827 := PB.run_ok hC18 (List.forall_mem_nil _) rC1827
theorem pC1828 : scC18.TieOK qC1828 := PB.run_ok hC18 (List.forall_mem_nil _) rC1828
theorem pC1829 : scC18.TieOK qC1829 := PB.run_ok hC18 (List.forall_mem_nil _) rC1829
theorem pC1830 : scC18.TieOK qC1830 := PB.run_ok hC18 (List.forall_mem_nil _) rC1830
theorem pC1831 : scC18.TieOK qC1831 := PB.run_ok hC18 (List.forall_mem_cons.2 ⟨pC1828, List.forall_mem_cons.2 ⟨pC1829, List.forall_mem_cons.2 ⟨pC1830, List.forall_mem_nil _⟩⟩⟩) rC1831
theorem pC1832 : scC18.TieOK qC1832 := PB.run_ok hC18 (List.forall_mem_nil _) rC1832
theorem pC1833 : scC18.TieOK qC1833 := PB.run_ok hC18 (List.forall_mem_nil _) rC1833
theorem pC1834 : scC18.TieOK qC1834 := PB.run_ok hC18 (List.forall_mem_nil _) rC1834
theorem pC1835 : scC18.TieOK qC1835 := PB.run_ok hC18 (List.forall_mem_nil _) rC1835
theorem pC1836 : scC18.TieOK qC1836 := PB.run_ok hC18 (List.forall_mem_nil _) rC1836
theorem pC1837 : scC18.TieOK qC1837 := PB.run_ok hC18 (List.forall_mem_nil _) rC1837
theorem pC1838 : scC18.TieOK qC1838 := PB.run_ok hC18 (List.forall_mem_nil _) rC1838
theorem pC1839 : scC18.TieOK qC1839 := PB.run_ok hC18 (List.forall_mem_nil _) rC1839
theorem pC1840 : scC18.TieOK qC1840 := PB.run_ok hC18 (List.forall_mem_nil _) rC1840
theorem pC1841 : scC18.TieOK qC1841 := PB.run_ok hC18 (List.forall_mem_nil _) rC1841
theorem pC1842 : scC18.TieOK qC1842 := PB.run_ok hC18 (List.forall_mem_nil _) rC1842
theorem pC1843 : scC18.TieOK qC1843 := PB.run_ok hC18 (List.forall_mem_nil _) rC1843
theorem pC1844 : scC18.TieOK qC1844 := PB.run_ok hC18 (List.forall_mem_nil _) rC1844
theorem pC1845 : scC18.TieOK qC1845 := PB.run_ok hC18 (List.forall_mem_nil _) rC1845
theorem pC1846 : scC18.TieOK qC1846 := PB.run_ok hC18 (List.forall_mem_nil _) rC1846
theorem pC1847 : scC18.TieOK qC1847 := PB.run_ok hC18 (List.forall_mem_nil _) rC1847
theorem pC1848 : scC18.TieOK qC1848 := PB.run_ok hC18 (List.forall_mem_nil _) rC1848
theorem pC1849 : scC18.TieOK qC1849 := PB.run_ok hC18 (List.forall_mem_nil _) rC1849
theorem pC1850 : scC18.TieOK qC1850 := PB.run_ok hC18 (List.forall_mem_nil _) rC1850
theorem pC1851 : scC18.TieOK qC1851 := PB.run_ok hC18 (List.forall_mem_nil _) rC1851
theorem pC1852 : scC18.TieOK qC1852 := PB.run_ok hC18 (List.forall_mem_nil _) rC1852
theorem pC1853 : scC18.TieOK qC1853 := PB.run_ok hC18 (List.forall_mem_nil _) rC1853
theorem pC1854 : scC18.TieOK qC1854 := PB.run_ok hC18 (List.forall_mem_nil _) rC1854
theorem pC1855 : scC18.TieOK qC1855 := PB.run_ok hC18 (List.forall_mem_nil _) rC1855
theorem pC1856 : scC18.TieOK qC1856 := PB.run_ok hC18 (List.forall_mem_nil _) rC1856
theorem pC1857 : scC18.TieOK qC1857 := PB.run_ok hC18 (List.forall_mem_nil _) rC1857
theorem pC1858 : scC18.TieOK qC1858 := PB.run_ok hC18 (List.forall_mem_nil _) rC1858
theorem pC1859 : scC18.TieOK qC1859 := PB.run_ok hC18 (List.forall_mem_nil _) rC1859
theorem pC1860 : scC18.TieOK qC1860 := PB.run_ok hC18 (List.forall_mem_nil _) rC1860
theorem pC1861 : scC18.TieOK qC1861 := PB.run_ok hC18 (List.forall_mem_nil _) rC1861
theorem pC1862 : scC18.TieOK qC1862 := PB.run_ok hC18 (List.forall_mem_nil _) rC1862
theorem pC1863 : scC18.TieOK qC1863 := PB.run_ok hC18 (List.forall_mem_nil _) rC1863
theorem pC1864 : scC18.TieOK qC1864 := PB.run_ok hC18 (List.forall_mem_nil _) rC1864
theorem pC1865 : scC18.TieOK qC1865 := PB.run_ok hC18 (List.forall_mem_nil _) rC1865
theorem pC1866 : scC18.TieOK qC1866 := PB.run_ok hC18 (List.forall_mem_nil _) rC1866
theorem pC1867 : scC18.TieOK qC1867 := PB.run_ok hC18 (List.forall_mem_nil _) rC1867
theorem pC1868 : scC18.TieOK qC1868 := PB.run_ok hC18 (List.forall_mem_nil _) rC1868
theorem pC1869 : scC18.TieOK qC1869 := PB.run_ok hC18 (List.forall_mem_nil _) rC1869
theorem pC1870 : scC18.TieOK qC1870 := PB.run_ok hC18 (List.forall_mem_nil _) rC1870
theorem pC1871 : scC18.TieOK qC1871 := PB.run_ok hC18 (List.forall_mem_nil _) rC1871
theorem pC1872 : scC18.TieOK qC1872 := PB.run_ok hC18 (List.forall_mem_nil _) rC1872
theorem pC1873 : scC18.TieOK qC1873 := PB.run_ok hC18 (List.forall_mem_nil _) rC1873
theorem pC1874 : scC18.TieOK qC1874 := PB.run_ok hC18 (List.forall_mem_nil _) rC1874
theorem pC1875 : scC18.TieOK qC1875 := PB.run_ok hC18 (List.forall_mem_nil _) rC1875
theorem pC1876 : scC18.TieOK qC1876 := PB.run_ok hC18 (List.forall_mem_nil _) rC1876
theorem pC1877 : scC18.TieOK qC1877 := PB.run_ok hC18 (List.forall_mem_nil _) rC1877
theorem pC1878 : scC18.TieOK qC1878 := PB.run_ok hC18 (List.forall_mem_nil _) rC1878
theorem pC1879 : scC18.TieOK qC1879 := PB.run_ok hC18 (List.forall_mem_nil _) rC1879
theorem pC1880 : scC18.TieOK qC1880 := PB.run_ok hC18 (List.forall_mem_nil _) rC1880
theorem pC1881 : scC18.TieOK qC1881 := PB.run_ok hC18 (List.forall_mem_nil _) rC1881
theorem pC1882 : scC18.TieOK qC1882 := PB.run_ok hC18 (List.forall_mem_nil _) rC1882
theorem pC1883 : scC18.TieOK qC1883 := PB.run_ok hC18 (List.forall_mem_nil _) rC1883
theorem pC1884 : scC18.TieOK qC1884 := PB.run_ok hC18 (List.forall_mem_nil _) rC1884
theorem pC1885 : scC18.TieOK qC1885 := PB.run_ok hC18 (List.forall_mem_nil _) rC1885
theorem pC1886 : scC18.TieOK qC1886 := PB.run_ok hC18 (List.forall_mem_nil _) rC1886
theorem pC1887 : scC18.TieOK qC1887 := PB.run_ok hC18 (List.forall_mem_nil _) rC1887
theorem pC1888 : scC18.TieOK qC1888 := PB.run_ok hC18 (List.forall_mem_nil _) rC1888
theorem pC1889 : scC18.TieOK qC1889 := PB.run_ok hC18 (List.forall_mem_nil _) rC1889
theorem pC1890 : scC18.TieOK qC1890 := PB.run_ok hC18 (List.forall_mem_nil _) rC1890
theorem pC1891 : scC18.TieOK qC1891 := PB.run_ok hC18 (List.forall_mem_nil _) rC1891
theorem pC1892 : scC18.TieOK qC1892 := PB.run_ok hC18 (List.forall_mem_nil _) rC1892
theorem pC1893 : scC18.TieOK qC1893 := PB.run_ok hC18 (List.forall_mem_nil _) rC1893
theorem pC1894 : scC18.TieOK qC1894 := PB.run_ok hC18 (List.forall_mem_nil _) rC1894
theorem pC1895 : scC18.TieOK qC1895 := PB.run_ok hC18 (List.forall_mem_nil _) rC1895
theorem pC1896 : scC18.TieOK qC1896 := PB.run_ok hC18 (List.forall_mem_cons.2 ⟨pC1894, List.forall_mem_cons.2 ⟨pC1895, List.forall_mem_nil _⟩⟩) rC1896
theorem pC1897 : scC18.TieOK qC1897 := PB.run_ok hC18 (List.forall_mem_nil _) rC1897
theorem pC1898 : scC18.TieOK qC1898 := PB.run_ok hC18 (List.forall_mem_nil _) rC1898
theorem pC1899 : scC18.TieOK qC1899 := PB.run_ok hC18 (List.forall_mem_nil _) rC1899
theorem pC18100 : scC18.TieOK qC18100 := PB.run_ok hC18 (List.forall_mem_nil _) rC18100
theorem kC180 : scC18.Cl nC180 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC180, List.forall_mem_nil _⟩) cC180
theorem kC181 : scC18.Cl nC181 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC181, List.forall_mem_cons.2 ⟨pC182, List.forall_mem_cons.2 ⟨pC183, List.forall_mem_cons.2 ⟨pC184, List.forall_mem_cons.2 ⟨pC185, List.forall_mem_nil _⟩⟩⟩⟩⟩) cC181
theorem kC182 : scC18.Cl nC182 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_nil _) cC182
theorem kC183 : scC18.Cl nC183 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1823, List.forall_mem_cons.2 ⟨pC1824, List.forall_mem_cons.2 ⟨pC1825, List.forall_mem_cons.2 ⟨pC1826, List.forall_mem_nil _⟩⟩⟩⟩) cC183
theorem kC184 : scC18.Cl nC184 := SB.run_ok hC18 (List.forall_mem_cons.2 ⟨kC183, List.forall_mem_nil _⟩) (List.forall_mem_cons.2 ⟨pC186, List.forall_mem_cons.2 ⟨pC187, List.forall_mem_cons.2 ⟨pC188, List.forall_mem_cons.2 ⟨pC189, List.forall_mem_cons.2 ⟨pC1810, List.forall_mem_cons.2 ⟨pC1811, List.forall_mem_cons.2 ⟨pC1813, List.forall_mem_cons.2 ⟨pC1814, List.forall_mem_cons.2 ⟨pC1815, List.forall_mem_cons.2 ⟨pC1816, List.forall_mem_cons.2 ⟨pC1817, List.forall_mem_cons.2 ⟨pC1818, List.forall_mem_cons.2 ⟨pC1819, List.forall_mem_cons.2 ⟨pC1820, List.forall_mem_cons.2 ⟨pC1821, List.forall_mem_cons.2 ⟨pC1822, List.forall_mem_cons.2 ⟨pC1827, List.forall_mem_cons.2 ⟨pC1831, List.forall_mem_cons.2 ⟨pC1832, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC184
theorem kC185 : scC18.Cl nC185 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1833, List.forall_mem_cons.2 ⟨pC1834, List.forall_mem_cons.2 ⟨pC1835, List.forall_mem_cons.2 ⟨pC1836, List.forall_mem_cons.2 ⟨pC1837, List.forall_mem_cons.2 ⟨pC1838, List.forall_mem_cons.2 ⟨pC1839, List.forall_mem_cons.2 ⟨pC1840, List.forall_mem_cons.2 ⟨pC1841, List.forall_mem_cons.2 ⟨pC1842, List.forall_mem_cons.2 ⟨pC1843, List.forall_mem_cons.2 ⟨pC1844, List.forall_mem_cons.2 ⟨pC1845, List.forall_mem_cons.2 ⟨pC1846, List.forall_mem_cons.2 ⟨pC1847, List.forall_mem_cons.2 ⟨pC1848, List.forall_mem_cons.2 ⟨pC1849, List.forall_mem_cons.2 ⟨pC1850, List.forall_mem_cons.2 ⟨pC1851, List.forall_mem_cons.2 ⟨pC1852, List.forall_mem_cons.2 ⟨pC1853, List.forall_mem_cons.2 ⟨pC1854, List.forall_mem_cons.2 ⟨pC1855, List.forall_mem_cons.2 ⟨pC1856, List.forall_mem_cons.2 ⟨pC1857, List.forall_mem_cons.2 ⟨pC1858, List.forall_mem_cons.2 ⟨pC1859, List.forall_mem_cons.2 ⟨pC1860, List.forall_mem_cons.2 ⟨pC1861, List.forall_mem_cons.2 ⟨pC1862, List.forall_mem_cons.2 ⟨pC1863, List.forall_mem_cons.2 ⟨pC1864, List.forall_mem_cons.2 ⟨pC1865, List.forall_mem_cons.2 ⟨pC1866, List.forall_mem_cons.2 ⟨pC1867, List.forall_mem_cons.2 ⟨pC1868, List.forall_mem_cons.2 ⟨pC1869, List.forall_mem_cons.2 ⟨pC1870, List.forall_mem_cons.2 ⟨pC1871, List.forall_mem_cons.2 ⟨pC1872, List.forall_mem_cons.2 ⟨pC1873, List.forall_mem_cons.2 ⟨pC1874, List.forall_mem_cons.2 ⟨pC1875, List.forall_mem_cons.2 ⟨pC1876, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC185
theorem kC186 : scC18.Cl (root true 36) := SB.run_ok hC18 (List.forall_mem_cons.2 ⟨kC180, List.forall_mem_cons.2 ⟨kC181, List.forall_mem_cons.2 ⟨kC182, List.forall_mem_cons.2 ⟨kC184, List.forall_mem_cons.2 ⟨kC185, List.forall_mem_nil _⟩⟩⟩⟩⟩) (List.forall_mem_nil _) cC186
theorem kC187 : scC18.Cl nC187 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1877, List.forall_mem_cons.2 ⟨pC1878, List.forall_mem_cons.2 ⟨pC1879, List.forall_mem_cons.2 ⟨pC1880, List.forall_mem_cons.2 ⟨pC1881, List.forall_mem_cons.2 ⟨pC1882, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) cC187
theorem kC188 : scC18.Cl nC188 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1883, List.forall_mem_cons.2 ⟨pC1884, List.forall_mem_cons.2 ⟨pC1885, List.forall_mem_cons.2 ⟨pC1886, List.forall_mem_cons.2 ⟨pC1887, List.forall_mem_cons.2 ⟨pC1888, List.forall_mem_cons.2 ⟨pC1889, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) cC188
theorem kC189 : scC18.Cl nC189 := SB.run_ok hC18 (List.forall_mem_nil _) (List.forall_mem_cons.2 ⟨pC1890, List.forall_mem_cons.2 ⟨pC1891, List.forall_mem_cons.2 ⟨pC1892, List.forall_mem_cons.2 ⟨pC1893, List.forall_mem_cons.2 ⟨pC1896, List.forall_mem_cons.2 ⟨pC1897, List.forall_mem_cons.2 ⟨pC1898, List.forall_mem_cons.2 ⟨pC1899, List.forall_mem_cons.2 ⟨pC18100, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩) cC189
theorem kC1810 : scC18.Cl (root false 36) := SB.run_ok hC18 (List.forall_mem_cons.2 ⟨kC187, List.forall_mem_cons.2 ⟨kC188, List.forall_mem_cons.2 ⟨kC189, List.forall_mem_nil _⟩⟩⟩) (List.forall_mem_nil _) cC1810

/-- **Box C18.** -/
theorem boxC18 : BoxOK 450799767388 453548546458 2 :=
  runsC18.box (C := scC18) (x := 453548546458) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (show scC18.top 21945 36 138 = true by decide +kernel) kC186 kC1810

end AK
