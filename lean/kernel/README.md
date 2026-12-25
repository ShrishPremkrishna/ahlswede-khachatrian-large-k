# How the certificate in `Cert/` was made

Nothing here has to be trusted: the Lean kernel checks the files of `Cert/` against the theorems of `AK/`.

`python3 make.py all` searches the 30 boxes and the point 2/5 of `boxes.txt` and writes their Lean files to `../Cert`; `make.py NAME` does one of them, `make.py closed` writes `../AK/ClosedAll.lean`.
It needs Python with numpy and mpmath and a C++ compiler; trees and the compiled search go to `scratch/`, or to the folder `KS_SCRATCH`. All of it takes about eight minutes of one core, and gives the files of `Cert/` byte for byte.

| file | what |
|---|---|
| `boxes.txt` | the boxes: ends, side of 2/5, size of the table |
| `make.py` | options of the search, one box after another |
| `zb.py`, `cover.py` | target, number `g0` and zones of a box; start of `box.py` |
| `box.py`, `baserows.py`, `zones.py` | the table of a box in exact integers |
| `search.cpp`, `tree.py` | the search, in the arithmetic of the Lean checker, and the reader of its tree |
| `mklow.py` | the two boxes for `n >= 4 k`, with the programs of `../kernel2` (compile `kernel2/search.cpp` to `search` in `KS_SCRATCH` first) |
| `mklean.py` | the Lean files of a box: `D` numbers, `R` checks of the table, `T` the tree in pieces, `B` the theorem of the box |

The texts in `Cert/` hold the table as differences between rows and of the tree only the kind of each node; `AK/CertText.lean` computes the rest when the file is compiled.
`search.cpp` has a few options that are not used here (`REL`, `SM`, `SPL`, `HT`, `THREE`, `PAIR`): the Lean checker has no leaf for them.
