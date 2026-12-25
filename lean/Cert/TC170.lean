import AK.CertText
import Cert.DC17

/-! # The search of box C17: constants, nodes and tie problems, written by `kernel/mklean.py` -/

namespace AK

open KSums

set_option maxRecDepth 100000

def scC17 : SB := ⟨tabC17.g, tabC17.p₁, tabC17.p₂, tabC17.h, tabC17.W, 21945, 2⟩

def qC170 : PB := ⟨5, bs% "n n n n n n f 50000 v 64533 n v 64513 v 65280 n n v 64513 v 65280 n v 65280 v 65422 n n n v 0 f 53000 n f 50300 v 64540 n n f 50030 v 64540 n v 64521 v 65280 n n n n v 0 f 50003 n f 57303 v 64540 n n f 57033 v 64540 n v 64521 v 65280 n n n v 0 v 0 n v 0 f 50303 n n v 0 f 50033 n f 57333 v 64548 n n n n n v 0 f 23777 n f 20077 v 64559 n n f 20707 v 64559 n v 64559 v 65280 n n n v 0 v 0 n v 0 f 23077 n n v 0 f 23707 n f 20007 v 64559 n n n n v 0 v 0 n v 0 f 20070 n n v 0 f 20700 n f 27000 v 64559 n n n v 0 v 0 n v 0 v 0 n n v 0 v 0 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0]]⟩
def qC171 : PB := ⟨5, bs% "n n n n n n f 50000 v 64559 n v 64559 v 65280 n n v 64559 v 65280 n v 65280 v 65422 n n n v 0 f 53000 n f 50300 v 64559 n n f 50030 v 64559 n v 64559 v 65280 n n n n v 0 f 50003 n f 57303 v 64559 n n f 57033 v 64559 n v 64559 v 65280 n n n v 0 v 0 n v 0 f 50303 n n v 0 f 50033 n f 57333 v 64559 n n n n n v 0 f 23777 n f 20077 v 64559 n n f 20707 v 64559 n v 64559 v 65280 n n n v 0 v 0 n v 0 f 23077 n n v 0 f 23707 n f 20007 v 64559 n n n n v 0 v 0 n v 0 f 20070 n n v 0 f 20700 n f 27000 v 64559 n n n v 0 v 0 n v 0 v 0 n n v 0 v 0 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0]]⟩
def qC172 : PB := ⟨5, bs% "n n n n n n f 50000 v 64527 n v 64507 v 65280 n n v 64507 v 65280 n v 65280 v 65422 n n n v 0 f 53000 n f 50300 v 64521 n n f 50030 v 64521 n v 64501 v 65280 n n n n v 0 f 50003 n f 57303 v 64521 n n f 57033 v 64521 n v 64501 v 65280 n n n v 0 v 0 n v 0 f 50303 n n v 0 f 50033 n f 57333 v 64515 n n n n n v 0 f 23777 n f 20077 v 64559 n n f 20707 v 64559 n v 64559 v 65280 n n n v 0 v 0 n v 0 f 23077 n n v 0 f 23707 n f 20007 v 64559 n n n n v 0 v 0 n v 0 f 20070 n n v 0 f 20700 n f 27000 v 64559 n n n v 0 v 0 n v 0 v 0 n n v 0 v 0 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0]]⟩
def qC173 : PB := ⟨5, bs% "n n n n n n f 50000 v 64336 n v 64307 v 65203 n n v 0 f 53000 n f 50300 v 64328 n n n v 64307 v 65203 n v 65203 v 65400 n n f 50030 v 64328 n v 64299 v 65203 n n n n v 0 f 50003 n f 57303 v 64328 n n v 0 v 0 n v 0 f 50303 n n n f 57033 v 64328 n v 64299 v 65203 n n v 0 f 50033 n f 57333 v 64318 n n n n n v 0 f 23777 n f 20077 v 64383 n n v 0 v 0 n v 0 f 23077 n n n f 20707 v 64383 n v 64356 v 65203 n n v 0 f 23707 n f 20007 v 64373 n n n n v 0 v 0 n v 0 f 20070 n n v 0 v 0 n v 0 v 0 n n n v 0 f 20700 n f 27000 v 64373 n n v 0 v 0 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 1, 0]]⟩
def qC174 : PB := ⟨5, bs% "n n n n n n f 50000 v 64351 n v 64323 v 65203 n n v 0 f 53000 n f 50300 v 64343 n n n v 0 f 50030 n f 57330 v 64343 n n v 0 v 0 n v 0 f 50330 n n n n v 64323 v 65203 n v 65203 v 65400 n n f 50003 v 64343 n v 64315 v 65203 n n n f 57033 v 64343 n v 64315 v 65203 n n v 0 f 50033 n f 57333 v 64333 n n n n n v 0 f 23777 n f 20077 v 64402 n n v 0 v 0 n v 0 f 23077 n n n v 0 v 0 n v 0 f 20007 n n v 0 v 0 n v 0 v 0 n n n n f 20770 v 64402 n v 64378 v 65203 n n v 0 f 23770 n f 20070 v 64395 n n n v 0 f 20700 n f 27000 v 64395 n n v 0 v 0 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0]]⟩
def qC175 : PB := ⟨5, bs% "n n n n n n f 50000 v 64336 n v 64323 v 65203 n n v 0 f 53000 n f 50300 v 64343 n n n v 0 f 50030 n f 57330 v 64343 n n v 0 v 0 n v 0 f 50330 n n n n v 64310 v 65203 n v 65203 v 65400 n n f 50003 v 64328 n v 64315 v 65203 n n n f 57033 v 64328 n v 64315 v 65203 n n v 0 f 50033 n f 57333 v 64333 n n n n n v 0 f 23777 n f 20077 v 64397 n n v 0 v 0 n v 0 f 23077 n n n v 0 v 0 n v 0 f 20007 n n v 0 v 0 n v 0 v 0 n n n n f 20770 v 64385 n v 64371 v 65203 n n v 0 f 23770 n f 20070 v 64390 n n n v 0 f 20700 n f 27000 v 64390 n n v 0 v 0 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 0, 1, 0, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0]]⟩
def qC176 : PB := ⟨2, bs% "n n n n f 50 v 64887 n v 64559 v 65372 n n v 0 f 53 n v 0 v 64887 n n n v 0 v 21580 n f 27 v 64887 n n v 0 v 0 n v 0 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC177 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 64559 v 65372 n n v 0 f 530 n f 503 v 64887 n n n v 0 v 21580 n f 270 v 64887 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC178 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 64887 v 65372 n n v 0 f 530 n f 503 v 64887 n n n v 0 f 207 n f 270 v 64887 n n v 0 v 0 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC179 : PB := ⟨5, bs% "n n n n n n f 50000 v 64336 n v 0 f 53000 n n v 64307 v 65203 n f 50300 v 64328 n n n v 64307 v 65203 n f 50030 v 64328 n n v 65203 v 65400 n v 64299 v 65203 n n n n v 0 f 50003 n v 0 v 0 n n f 57303 v 64328 n v 0 f 50303 n n n f 57033 v 64328 n v 0 f 50033 n n v 64299 v 65203 n f 57333 v 64318 n n n n n v 0 f 23777 n v 0 v 0 n n f 20077 v 64383 n v 0 f 23077 n n n f 20707 v 64383 n v 0 f 23707 n n v 64356 v 65203 n f 20007 v 64373 n n n n v 0 v 0 n v 0 v 0 n n v 0 f 20070 n v 0 v 0 n n n v 0 f 20700 n v 0 v 0 n n f 27000 v 64373 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0], [1, 0, 0, 0, 1, 0]]⟩
def qC1710 : PB := ⟨5, bs% "n n n n n n f 50000 v 64351 n v 0 f 53000 n n v 64323 v 65203 n f 50300 v 64343 n n n v 0 f 50030 n v 0 v 0 n n f 57330 v 64343 n v 0 f 50330 n n n n v 64323 v 65203 n f 50003 v 64343 n n v 65203 v 65400 n v 64315 v 65203 n n n f 57033 v 64343 n v 0 f 50033 n n v 64315 v 65203 n f 57333 v 64333 n n n n n v 0 f 23777 n v 0 v 0 n n f 20077 v 64402 n v 0 f 23077 n n n v 0 v 0 n v 0 v 0 n n v 0 f 20007 n v 0 v 0 n n n n f 20770 v 64402 n v 0 f 23770 n n v 64378 v 65203 n f 20070 v 64395 n n n v 0 f 20700 n v 0 v 0 n n f 27000 v 64395 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0]]⟩
def qC1711 : PB := ⟨5, bs% "n n n n n n f 50000 v 64887 n v 0 f 53000 n n v 64887 v 65372 n f 50300 v 64887 n n n v 0 f 50030 n v 0 v 0 n n f 57330 v 64887 n v 0 f 50330 n n n n v 64887 v 65372 n f 50003 v 64887 n n v 65372 v 65463 n v 64887 v 65372 n n n f 57033 v 64887 n v 0 f 50033 n n v 64887 v 65372 n f 57333 v 64887 n n n n n v 0 f 23777 n v 0 v 0 n n f 20077 v 64887 n v 0 f 23077 n n n v 0 v 0 n v 0 v 0 n n v 0 f 20007 n v 0 v 0 n n n n f 20770 v 64887 n v 0 f 23770 n n v 64887 v 65372 n f 20070 v 64887 n n n v 0 f 20700 n v 0 v 0 n n f 27000 v 64887 n v 0 f 20000", 1, [[1, 1, 1, 1, 1, 1], [1, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0], [1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0]]⟩
def qC1712 : PB := ⟨2, bs% "n n n n f 50 v 64887 n v 0 f 53 n n v 64559 v 65372 n v 0 v 64887 n n n v 0 v 21580 n v 0 v 0 n n f 27 v 64887 n v 0 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC1713 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 0 f 530 n n v 64559 v 65372 n f 503 v 64887 n n n v 0 v 21580 n v 0 v 0 n n f 270 v 64887 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1714 : PB := ⟨3, bs% "n n n n f 500 v 64887 n v 0 f 530 n n v 64887 v 65372 n f 503 v 64887 n n n v 0 f 207 n v 0 v 0 n n f 270 v 64887 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1715 : PB := ⟨3, bs% "n n n n f 500 v 65400 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 65334 v 65498 n f 207 v 65372 n n f 270 v 65372 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1716 : PB := ⟨3, bs% "n n n n f 500 v 65372 n v 0 f 530 n n v 0 f 503 n v 0 v 0 n n n v 65372 v 65498 n f 207 v 65372 n n f 270 v 65372 n v 0 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1717 : PB := ⟨2, bs% "n n n n f 50 v 64887 n v 0 f 53 n n v 64559 v 65372 n v 0 v 64559 n n n v 0 v 26022 n v 0 v 0 n n f 27 v 64887 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1718 : PB := ⟨2, bs% "n n n n f 50 v 64399 n v 0 f 53 n n v 0 v 25898 n v 0 v 0 n n n v 64257 v 65203 n v 0 v 64267 n n f 27 v 64304 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1719 : PB := ⟨2, bs% "n n n n f 50 v 64501 n v 0 f 53 n n v 0 v 38089 n v 0 v 0 n n n v 64239 v 65203 n v 0 v 64253 n n f 27 v 64390 n v 0 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1720 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65334 f 2", 1, [[1, 1]]⟩
def qC1721 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65372 f 2", 1, [[1, 1]]⟩
def qC1722 : PB := ⟨1, bs% "n n n f 5 v 0 v 64887 n v 0 n v 65400 f 2", 1, [[1, 1]]⟩
def qC1723 : PB := ⟨1, bs% "n n f 5 v 64887 n v 0 f 2", 1, [[1, 1]]⟩
def qC1724 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64054 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1725 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64051 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1726 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64057 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1727 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64054 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1728 : PB := ⟨1, bs% "n n n f 5 v 65422 n v 0 v 64049 n n v 0 v 65372 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1729 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64026 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1730 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 63996 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1731 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64032 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1732 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64042 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1733 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64047 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1734 : PB := ⟨1, bs% "n n n f 5 v 65400 n v 0 v 64046 n n v 0 v 65334 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1735 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 63159 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1736 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64053 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1737 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 63969 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1738 : PB := ⟨1, bs% "n n n f 5 v 65334 n v 0 v 63982 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1739 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64032 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1740 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64042 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1741 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64047 n n v 0 v 65203 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1742 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64047 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1743 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64047 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1744 : PB := ⟨1, bs% "n n n f 5 v 65372 n v 0 v 64046 n n v 0 v 65280 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1745 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64028 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1746 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64044 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1747 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64047 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1748 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64039 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1749 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64046 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1750 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64174 n n v 0 v 65084 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1751 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64158 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1752 : PB := ⟨1, bs% "n n n f 5 v 65280 n v 0 v 64164 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1753 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64178 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1754 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64164 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1755 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64150 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1756 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64175 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1757 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64177 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1758 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64179 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1759 : PB := ⟨1, bs% "n n n f 5 v 65203 n v 0 v 64178 n n v 0 v 64887 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1760 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64167 n n v 0 v 64559 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1761 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64178 n n v 0 v 64546 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1762 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64178 n n v 0 v 64537 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1763 : PB := ⟨1, bs% "n n n f 5 v 65084 n v 0 v 64178 n n v 0 v 64542 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1764 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64182 n n v 0 v 64261 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1765 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64177 n n v 0 v 64263 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1766 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64158 n n v 0 v 64264 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1767 : PB := ⟨1, bs% "n n n f 5 v 64559 n v 0 v 63951 n n v 0 v 64180 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1768 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64163 n n v 0 v 64218 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1769 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64177 n n v 0 v 64213 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1770 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64179 n n v 0 v 64212 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1771 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64178 n n v 0 v 64213 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1772 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64178 n n v 0 v 64211 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1773 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64178 n n v 0 v 64212 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1774 : PB := ⟨1, bs% "n n n f 5 v 64887 n v 0 v 64178 n n v 0 v 64218 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1775 : PB := ⟨1, bs% "n n n f 5 v 64271 n v 0 v 63935 n n v 0 v 63935 n v 0 f 2", 1, [[1, 1, 1]]⟩
def qC1776 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 65203 f 530 n n v 65203 f 503 n v 65463 v 65203 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 65280 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1777 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 65203 f 530 n n v 65203 f 503 n v 65472 v 65203 n n n v 0 v 0 n f 207 v 0 n n f 270 v 0 n v 65203 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 1, 0]]⟩
def qC1778 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 65400 f 53 n n v 0 v 0 n v 0 v 0 n n n v 65372 v 0 n v 65502 v 65334 n n f 27 v 0 n v 65372 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC1779 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 65400 f 530 n n v 0 v 0 n f 503 v 0 n n n v 65372 v 0 n v 65502 v 65334 n n f 270 v 0 n v 65372 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1780 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 65400 f 530 n n v 0 v 0 n f 503 v 0 n n n v 65400 f 207 n v 65502 v 65372 n n f 270 v 0 n v 65372 f 200", 1, [[1, 1, 1, 1], [1, 1, 0, 0], [0, 1, 1, 0]]⟩
def qC1781 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64559 f 53 n n v 64284 v 0 n v 65203 v 64280 n n n v 0 v 0 n v 38089 v 0 n n f 27 v 0 n v 64559 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1782 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64525 f 53 n n v 64280 v 0 n v 65203 v 64277 n n n v 0 v 0 n v 37878 v 0 n n f 27 v 0 n v 64546 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1783 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64509 f 53 n n v 64283 v 0 n v 65203 v 64280 n n n v 0 v 0 n v 37854 v 0 n n f 27 v 0 n v 64556 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1784 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64484 f 53 n n v 64284 v 0 n v 65203 v 64281 n n n v 0 v 0 n v 26146 v 0 n n f 27 v 0 n v 64531 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1785 : PB := ⟨1, bs% "n n n n f 5 v 0 n v 64423 v 0 n n v 64279 v 0 n v 65203 v 64275 n n n v 0 v 0 n v 26146 v 0 n n v 0 v 0 n v 64476 f 2", 1, [[1, 0]]⟩
def qC1786 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64423 v 0 n n v 64279 v 0 n v 65203 v 64275 n n n v 0 v 0 n v 26146 v 0 n n f 53 v 0 n v 64476 f 20", 1, [[1, 1, 1, 1], [0, 0, 1, 1]]⟩
def qC1787 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64429 f 53 n n v 64276 v 0 n v 65203 v 64274 n n n v 0 v 0 n v 26146 v 0 n n f 27 v 0 n v 64469 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1788 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64288 f 53 n n v 64264 v 0 n v 65084 v 64261 n n n v 0 v 0 n v 25984 v 0 n n f 27 v 0 n v 64312 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1789 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 64494 f 53 n n v 0 v 0 n v 25295 v 0 n n n v 64278 v 0 n v 65203 v 64263 n n f 27 v 0 n v 64368 f 20", 1, [[1, 1, 1, 1], [1, 1, 0, 0]]⟩
def qC1790 : PB := ⟨2, bs% "n n n n f 50 v 0 n v 0 v 0 n n v 65372 f 53 n v 0 v 0 n n n v 65372 v 0 n f 27 v 0 n n v 65495 v 65334 n v 65334 f 20", 1, [[1, 0, 0], [0, 1, 0]]⟩
def qC1791 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65372 f 530 n f 503 v 0 n n n v 65372 v 0 n f 270 v 0 n n v 65495 v 65334 n v 65334 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def qC1792 : PB := ⟨3, bs% "n n n n f 500 v 0 n v 0 v 0 n n v 65372 f 530 n f 503 v 0 n n n v 65372 f 207 n f 270 v 0 n n v 65498 v 65372 n v 65372 f 200", 1, [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 1, 0]]⟩
def nC170 : Nd := ⟨[⟨false, 1011550697554, 1099511627776⟩, ⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18066185507151, 1099511627776⟩
def nC171 : Nd := ⟨[⟨true, 859818092921, 1011550697554⟩, ⟨true, 930626641750, 1011550697554⟩, ⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 8038345936209, 1011550697554⟩
def nC172 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9498406074450, 930626641750⟩
def nC173 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1011550697554⟩
def nC174 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1011550697554⟩
def nC175 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨true, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩
def nC176 : Nd := ⟨[⟨true, 1099511627776, 1099511627776⟩], 0, 19791209299968, 934584883610⟩
def nC178 : Nd := ⟨[⟨true, 930626641750, 1011550697554⟩, ⟨true, 934584883610, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 544420230304, 1088840460609, 1011550697554⟩
def nC179 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1011550697554⟩
def nC1710 : Nd := ⟨[⟨true, 934584883610, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 9498406074450, 1099511627776⟩
def nC1711 : Nd := ⟨[⟨false, 934584883610, 1099511627776⟩, ⟨false, 1099511627776, 1099511627776⟩], 0, 18996812148900, 1099511627776⟩

end AK
