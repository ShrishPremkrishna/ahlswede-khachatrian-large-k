# The boxes for biases in (1/3, 1/2)

30 boxes and the point 2/5 cover `(1/3, 1/2)`. How the checker works: [CHECKER.md](CHECKER.md). The 25 boxes and 7 source boxes of the proof for `3 k < n < 4 k` are in [published/BOXES.md](published/BOXES.md), the two boxes `S00` and `C00` for `n >= 4 k` in [STATE.md](STATE.md).

* `grid, rows`: columns of the table for one unit of length, and rows.
* `g0`, `target`: the claimed minimum `low p` is at least `g0` and below the target for every bias of the box. Exact values are these numbers over `2^16` in `Cert/`.
* `zones`: how many leaves lie in the zone of "at least two of three", "at most one of five", "at least three of five", "neither of two", in this order.
* `nodes`, `ties`, `lookups`: nodes of the main search, leaves that use a tie problem, lookups in the table, all as counted by the search program.
* **C12, C19** end where two families have the same probability (.39526... and .41450...). The least probability has a local maximum there.
* **P** is the point 2/5, where seven weights can tie in ways that no other bias allows; it takes a fifth of the time.
* **C30** ends at 1/2, where `low p` tends to 1/4.

Times (seconds) and memory (GB) are of the clean `check.sh` of these Lean files, in a fresh clone, on December 25, 2026 (MacBook Pro M4 Pro, three files at a time, one core per file; the start of Lean, 2 GB of imports included). Search: all files `TX*`. Table: `DX`, all `RX*` and `BX`. Memory: the largest file.

| box | from | to | grid, rows | `g0` | target | zones | nodes | ties | lookups | search, s | search, GB | table, s | table, GB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| C01 | 1/3 | 0.345 | 128, 60 | 0.2592 | 0.2749 | 3, 0, 0, 0 | 1,260 | 2 | 3,082 | 2 | 2.0 | 21 | 3.4 |
| C02 | 0.345 | 0.355 | 128, 60 | 0.2749 | 0.2886 | 2, 0, 0, 0 | 7,549 | 6 | 34,190 | 6 | 2.5 | 21 | 3.4 |
| C03 | 0.355 | 0.36 | 128, 60 | 0.2886 | 0.2955 | 5, 0, 0, 0 | 2,255 | 8 | 7,144 | 3 | 2.2 | 21 | 3.4 |
| C04 | 0.36 | 0.365 | 128, 60 | 0.2955 | 0.3024 | 4, 0, 0, 0 | 11,471 | 10 | 44,346 | 8 | 2.6 | 21 | 3.4 |
| C05 | 0.365 | 0.37 | 128, 118 | 0.3024 | 0.3094 | 7, 0, 0, 0 | 4,290 | 20 | 13,758 | 4 | 2.4 | 32 | 3.4 |
| C06 | 0.37 | 0.375 | 128, 118 | 0.3094 | 0.3164 | 5, 0, 0, 0 | 50,078 | 85 | 318,860 | 40 | 3.0 | 32 | 3.4 |
| C07 | 0.375 | 0.38 | 256, 118 | 0.3164 | 0.3235 | 7, 0, 0, 0 | 8,870 | 58 | 40,972 | 8 | 2.6 | 56 | 4.2 |
| C08 | 0.38 | 0.384 | 256, 118 | 0.3235 | 0.3291 | 25, 0, 0, 0 | 30,192 | 91 | 291,528 | 34 | 3.4 | 56 | 4.2 |
| C09 | 0.384 | 0.388 | 256, 232 | 0.3291 | 0.3348 | 19, 0, 0, 0 | 38,288 | 120 | 509,044 | 55 | 4.2 | 100 | 4.2 |
| C10 | 0.388 | 0.391 | 256, 175 | 0.3348 | 0.3391 | 29, 0, 0, 0 | 93,786 | 128 | 1,104,204 | 135 | 4.0 | 78 | 4.2 |
| C11 | 0.391 | 0.3932 | 256, 232 | 0.3391 | 0.3422 | 47, 1, 0, 0 | 75,951 | 107 | 1,153,474 | 141 | 4.1 | 100 | 4.3 |
| C12 | 0.3932 | 0.39526 | 256, 232 | 0.3422 | 0.3452 | 76, 4, 0, 0 | 151,271 | 141 | 2,409,518 | 276 | 4.3 | 100 | 4.2 |
| C13 | 0.39526 | 0.397 | 256, 232 | 0.3422 | 0.3452 | 75, 2, 0, 0 | 101,834 | 157 | 1,661,620 | 192 | 4.4 | 101 | 4.2 |
| C14 | 0.397 | 0.3985 | 256, 232 | 0.3396 | 0.3422 | 21, 1, 0, 0 | 72,674 | 124 | 994,780 | 126 | 3.5 | 101 | 4.2 |
| C15 | 0.3985 | 0.4 | 256, 175 | 0.3370 | 0.3396 | 0, 1, 0, 0 | 31,576 | 180 | 496,598 | 52 | 4.4 | 79 | 4.2 |
| C16 | 0.4 | 0.405 | 256, 118 | 0.3174 | 0.3261 | 0, 0, 5, 0 | 7,497 | 11 | 53,356 | 8 | 2.8 | 56 | 4.2 |
| C17 | 0.405 | 0.41 | 256, 175 | 0.3261 | 0.3349 | 0, 0, 4, 0 | 40,281 | 103 | 480,474 | 52 | 3.7 | 79 | 4.3 |
| C18 | 0.41 | 0.4125 | 256, 175 | 0.3349 | 0.3392 | 0, 0, 5, 3 | 34,552 | 105 | 351,992 | 50 | 3.7 | 79 | 4.3 |
| C19 | 0.4125 | 0.41451 | 256, 175 | 0.3392 | 0.3428 | 0, 0, 5, 3 | 58,013 | 139 | 720,188 | 90 | 3.8 | 79 | 4.2 |
| C20 | 0.41451 | 0.417 | 256, 175 | 0.3399 | 0.3428 | 0, 0, 4, 3 | 65,323 | 133 | 918,818 | 113 | 4.0 | 79 | 4.3 |
| C21 | 0.417 | 0.42 | 256, 175 | 0.3364 | 0.3399 | 0, 0, 0, 3 | 49,292 | 71 | 781,832 | 76 | 4.0 | 79 | 4.3 |
| C22 | 0.42 | 0.425 | 256, 175 | 0.3306 | 0.3364 | 0, 0, 0, 2 | 30,944 | 44 | 399,052 | 44 | 4.0 | 78 | 4.3 |
| C23 | 0.425 | 0.43 | 256, 118 | 0.3249 | 0.3306 | 0, 0, 0, 2 | 11,743 | 13 | 99,144 | 13 | 3.0 | 56 | 4.3 |
| C24 | 0.43 | 0.435 | 128, 118 | 0.3192 | 0.3249 | 0, 0, 0, 2 | 13,317 | 8 | 67,052 | 10 | 2.8 | 32 | 3.4 |
| C25 | 0.435 | 0.44 | 128, 118 | 0.3136 | 0.3192 | 0, 0, 0, 2 | 1,957 | 5 | 5,686 | 3 | 2.1 | 32 | 3.4 |
| C26 | 0.44 | 0.45 | 128, 118 | 0.3025 | 0.3136 | 0, 0, 0, 2 | 4,344 | 5 | 15,806 | 4 | 2.4 | 32 | 3.4 |
| C27 | 0.45 | 0.46 | 128, 60 | 0.2916 | 0.3025 | 0, 0, 0, 2 | 3,272 | 7 | 10,854 | 4 | 2.2 | 21 | 3.4 |
| C28 | 0.46 | 0.47 | 128, 60 | 0.2809 | 0.2916 | 0, 0, 0, 1 | 300 | 0 | 524 | 2 | 2.0 | 22 | 3.4 |
| C29 | 0.47 | 0.48 | 64, 60 | 0.2704 | 0.2809 | 0, 0, 0, 1 | 1,635 | 0 | 4,540 | 3 | 2.0 | 15 | 3.0 |
| C30 | 0.48 | 0.5 | 64, 60 | 0.2500 | 0.2704 | 0, 0, 0, 1 | 1,789 | 0 | 5,650 | 3 | 2.1 | 14 | 3.0 |
| P | 2/5 | 2/5 | 256, 347 | 0.3520 | 0.3520 | 148, 0, 0, 1 | 250,258 | 201 | 8,029,864 | 691 | 6.1 | 146 | 4.3 |
| all | | | | | | | 1,255,862 | 2,082 | 21,027,950 | 2,247 | | 1,819 | |

All 338 files of `Cert/`: 68 minutes if their times are added up. Sources 5.3 MB, compiled files 0.2 GB. The tables have 8.0 million entries.

`kernel/make.py all` writes these files again in 8 minutes of one core, byte for byte the same (checked on the machine above; another compiler or processor may round differently in the search and find another tree, which the kernel would check just as well).
