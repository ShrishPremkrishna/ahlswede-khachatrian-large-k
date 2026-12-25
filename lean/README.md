# The conjecture of Ahlswede and Khachatrian for large k, in Lean

`AK/Statement.lean` (with `KSums/Statement.lean`) holds the statements and nothing else; `AKAll.lean` and `AK/Final.lean` hold the final theorems.

| Theorem | Statement |
| --- | --- |
| `AK.akLargeAll : AKLarge` | the conjecture of Ahlswede and Khachatrian (2003) for all large `k` and every `n > k`: the largest families of `k`-subsets of `n` points without a perfect fractional matching have as many members as the largest `H_s` |
| `AK.exactTwoFourAll : ExactTwoFour` | for large `k` and `2 k < n < 4 k`: the least number of nonnegative `k`-sums of `n` reals of nonnegative total, and all cases of equality |
| `AK.largestBelowAll : LargestBelow` | for large `k` and `2 k < n < 3 k`: every largest family without a perfect fractional matching is the complement of one of the extremal families of the line above; `AK.largest_converse` is the converse |
| `AK.bitGapAll : BitGap` | independent bits with bias in (1/3, 1/2): a signed halfspace through the mean whose probability is close to the least one, `low p`, is close to one of the extremal families, uniformly in the bias and the weights; the bound `low p` itself is `AK.low_le_half` |
| `AK.starLarge : StarLarge` | for large `k` and every `n >= 4 k`: the star bound, with equality only for full stars; that they attain it is `AK.star_least` |
| `AK.exactThree` | the exact minimum with all cases of equality for `n = 3 k` and every `k >= 1` |
| `AK.stable : Stability` | for `n / k` in a compact part of `(2, ∞)` and large `k`: if a family is given by the number of points in a set `J` of bounded size and satisfies the condition `Kind.Q`, then nonnegative `k`-sums that are near it, and not more than its members, are that family |

**The conjecture as printed.** `AK/Printed.lean` has Conjecture 1 of the paper of 2003 once more, written from the paper alone (pages 29, 30 and 33) by a separate AI session, which wrote no other part of this proof, with mathlib only: 0-1 vectors of weight `k`, nonnegative combinations, the printed sums of products of binomials.
`Printed.conj1_large`, in `AK/PrintedProof.lean`, derives it for all large `k` and every `n > k` from `AK.akLargeAll`.

`AK/Remarks.lean` and `AK/PrintedProof.lean` have short statements that the main proof does not need in this form:

| Theorem | Statement |
| --- | --- |
| `AK.low_le_half` | for bias `p` in (1/3, 1/2) and every finite list of real weights the centred sum of independent bits is nonnegative with probability at least `low p` |
| `AK.star_attained` | for `1 <= k < n` every full star is the family of the nonnegative `k`-sums of some numbers of total 0 |
| `AK.card_star` | a full star has `C(n-1, k-1)` members |
| `AK.star_least` | for large `k` and `n >= 4 k` the least number of nonnegative `k`-sums of `n` numbers of nonnegative total is `C(n-1, k-1)` |
| `AK.largest_converse` | for large `k` and `2 k < n < 3 k` the complement of an extremal family with the least number of members is a largest family without a perfect fractional matching |
| `AK.side_pos` | `n_s >= 1` for `1 <= k < n` and `s >= 1` |
| `AK.side_unique` | `n_s` is the only integer `j` with `j k < n s <= (j + 1) k` |
| `AK.compl_famH_few` | the complement of `H_s` consists of the `k`-sets with at most `s - 1` of the first `n_s` points |
| `AK.compl_famH_many` | for `1 <= s <= k` it also consists of the `k`-sets with more than `k - s` of the other points, whose number is the least `j` with `j k > n (k - s)` |
| `AK.compl_famH_wins` | for `1 <= s <= k` it is the family of the nonnegative `k`-sums of some numbers of total 0 |
| `AK.admitted_compl` | for `2 k < n < 4 k` each extremal family is, up to a permutation of the points, the complement of some `H_s` |
| `AK.star_compl` | the same for each full star and every `n > k` |
| `AK.Q_iff` | for `n >= 2 k`, `1 <= s <= k` and `j < n - k`: "at most `s - 1` of `j` points" satisfies the condition `Q` of the stability theorem exactly if `n s <= (j + 1) k` |
| `AK.side_iff_Q` | so `n_s`, if it is below `n - k`, is the only such `j` with `Q` and `j k < n s` |
| `AK.Q_side` | the kind of the complement of `H_s` satisfies `Q` if `n >= 2 k` and `n_s < n - k` |
| `AK.card_lt_of_wins` | if "at most `s - 1` points of `J`" comes from equal negative numbers on `J` and equal numbers elsewhere, of total 0, and some `k`-set has exactly `s` points in `J`, then `#J k < n s` |
| `AK.admitted_Q` | the extremal families for `2 k < n < 4 k` satisfy `Q` for `k >= 6` |
| `AK.wins_neg` | for equal negative numbers on a set `J` and equal numbers elsewhere, of total 0, a `k`-set with `t` points in `J` has nonnegative sum exactly if `t n <= k #J` |
| `AK.wins_pos` | for equal positive numbers on `J` exactly if `t n >= k #J` |
| `AK.five_neg` | with five equal negative numbers a `k`-set wins exactly if it has at most two of the five for `2 n = 5 k`, and at most one for `5 k < 2 n < 6 k` |
| `AK.five_pos` | with five equal positive numbers exactly if it has at least two of the five for `2 n = 5 k`, and at least three for `4 k < 2 n < 5 k` |
| `AK.wins_centred` | the numbers less their mean have total 0, and if the total was nonnegative, their nonnegative `k`-sums are among those of the numbers themselves |
| `AK.least_total_zero` | so the least number of nonnegative `k`-sums is the same over all numbers of total 0 and over all of nonnegative total |
| `AK.ak_iff` | the conjecture for `n` and `k` says that the complement of some `H_s` has the least number of nonnegative `k`-sums of `n` numbers of total 0 |
| `AK.ak_mirror` | for `k < n <= 2 k` the conjecture for `n` and `n - k` gives it for `n` and `k` |
| `Printed.conj1_of_AKAt` | for each `n` and `k` the statement `AKAt` gives the conjecture as printed |
| `Printed.conj1_large` | the conjecture as printed holds for all large `k` and every `n > k` |

"Large `k`" means that some bound `K` exists; no value for it is given. The conjecture for every `k` (`AKConjecture` in the statement file) is not proved here.

For `n >= 4 k` and **all** `k` the star bound (the conjecture of Manickam, Miklós and Singhi) is a theorem of L. Fan and Y. Chen, arXiv:2611.41040, and they come first. The proof here is for large `k` and is only there so that no theorem from outside is used.

No theorem has an unproved hypothesis. There is no `sorry` and no `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`. The computations run in the kernel (`decide +kernel`).

## Rebuild

    lake exe cache get          # mathlib, compiled, into .lake/packages; or set LEAN_PACKAGE_DIR to a folder with the packages of lake-manifest.json
    ./check.sh                  # JOBS=n files at a time (4); KEEP=1 goes on after an interruption
    ./second-kernel.sh          # after check.sh; JOBS=n threads (2)

Needed: Lean as in `lean-toolchain`, installed with `elan`, and Python 3. Single files: `./build.py AK/Main` builds a file and all it imports.

* `check.sh` builds every file from the sources and stops at an error, a warning, a forbidden word, an axiom that is not one of the three, new notation, macros or unknown attributes, or an elaborator outside the three files that read the certificate's texts.
  It compares with `definitions.txt` (every definition in the statements, as Lean prints it), `parts.txt` (what is proved without the computation of `Cert/`, and from it) and `final.txt` (the final theorems, the short statements, and their axioms).
* `second-kernel.sh` lets two proof checkers written independently of Lean's own kernel (`con-leche` and `nanoda`, both part of the Lean toolchain) read the theorems of both tables with all they use, mathlib included, and compares them with `Challenge.lean`, which states them from the statement files alone.

**Result.** On December 25, 2026, both scripts passed on these Lean files, in a fresh clone. `check.sh`: 871 files, no errors, no warnings, the three standard axioms. `second-kernel.sh`: `con-leche` and `nanoda` accept all 34 theorems of the two tables,
and `con-leche` finds them, with all definitions in them, the same as in `Challenge.lean`; the export has 94,794 declarations, mathlib's included. Measured on a laptop (MacBook Pro M4 Pro) with other work running:

| | time | memory | disk |
| --- | --- | --- | --- |
| `check.sh`, `JOBS=3` | 38 minutes (57 with `JOBS=2`); the times of the files add up to 113 | up to 6.1 GB for one file, 2 GB of it mathlib, which all files share. `JOBS=4` wants about 16 GB free | 51 MB of sources (6 MB compressed), 0.5 GB of compiled files, 7.5 GB for mathlib |
| `second-kernel.sh`, `JOBS=2` | 91 minutes, 46 of them for `con-leche` | 10 GB | 0.7 GB for the export, deleted at the end |

## What a reader has to trust

The two statement files (85 and 162 lines) with the definitions of mathlib that they use, Lean's reading of these lines, and one of the three kernels with its arithmetic of large numbers; for `con-leche` and `nanoda` also `leanexport`, which writes the compiled proof out for them.
Instead of the two files, `AK/Printed.lean` (37 lines) is enough for the conjecture itself. Not the rest of the Lean files, nor the programs that found the certificate, nor the elaborators that read its texts: these only write terms, and the kernels check the terms.

## What is where

* `KSums/`: the proof for `3 k < n < 4 k` with its certificate, unchanged from <https://github.com/ShrishPremkrishna/nonnegative-k-sums-threshold>. The notes in `published/` and the programs in `kernel2/` are from there too; the scripts and text files these notes speak of are in that repository.
* `AK/`: the rest: about 4,400 lines of proof by hand, and 3,100 lines for the checker for biases in (1/3, 1/2). [STATE.md](STATE.md) goes through the proof by hand, [CHECKER.md](CHECKER.md) through the checker.
* `Cert/`: the certificate for biases in (1/3, 1/2), 338 files; [BOXES.md](BOXES.md) has the boxes with sizes and times.
* `kernel/`: the programs that wrote `Cert/` and the two boxes for `n >= 4 k`; see [kernel/README.md](kernel/README.md).
