# The proof by hand, file by file

The final theorems, how to rebuild them, and the last full check (these Lean files, in a fresh clone, 871 files, both kernels): [README.md](README.md). The computation: [CHECKER.md](CHECKER.md), [BOXES.md](BOXES.md).

## How it goes

1. **Duality** (`Dual`, `Conj`). A family of `k`-sets has no perfect fractional matching exactly if some `n` numbers of total 0 have negative sum on all its members. So the largest such family is the complement of the fewest nonnegative `k`-sums.
2. **Bits** (`Interface`, `Zone`, `Gap`). For large `k` a random `k`-set is close to `n` independent trials with probability `p = k / n`. For these the least probability of a nonnegative centred sum is known exactly for `p` in (1/3, 1/2) (`Closed`, from the computation),
   with a gap: a list whose probability is close to the least one is near one of the families "at least two of three", "at most one of five", "at least three of five", "neither of two" (`BitGap`).
3. **From bits to `k`-sets** (`Transfer`, `Approx`, `Least`, `Below`). One small shift of the numbers makes the error of the comparison small, not zero. So the nonnegative `k`-sums are nearly one of the families, and not more than its members.
4. **Stability** (`Cube`, `Small`, `Mean`, `Stable`, `Stability`; `NearTwo`, `TwoStable` near `n = 2 k`). Then they are that family. This gives the exact minimum for `2 k < n < 3 k`.
5. **The other ranges.** `3 k < n < 4 k` is the published theorem (`KSums.exactMinimum`), `n = 3 k` is `Three`, `n >= 4 k` is `Above`, with `Many`, `LowBox` and `Ball`. For the conjecture, `n = 2 k` is direct and `n < 2 k` is the mirror image of `n > 2 k` (`Conj`, `Main`).

"Computation" below means `Closed` (`AK/Interface.lean`), proved in `AK/ClosedAll.lean`. `AK/Final.lean` puts in the published theorem, `ExactMinimum (1/3)`, and `AKAll.lean` puts in `Closed`; then no hypothesis is left.

## The theorems of the parts

| Theorem | Hypotheses | File |
|---|---|---|
| `bitGap_of_closed`: the inequality for bits with equality only near the families | `Closed` | `Gap` |
| `exactBelow`: exact minimum and all equality cases, 2k < n < 3k, k large | `BitGap` | `Below` |
| `exact_three`: the same for n = 3k, every k ≥ 1 | none | `Three` |
| `exactTwoFour`: the same for 2k < n < 4k, k large | `BitGap`, `ExactMinimum (1/3)` | `Main` |
| `largestBelow`: the largest families without a perfect fractional matching, 2k < n < 3k | `BitGap` | `Main` |
| `akMiddle`: the conjecture of Ahlswede and Khachatrian, 4k/3 < n < 4k, k large | `BitGap`, `ExactMinimum (1/3)` | `Main` |
| `akLarge`: the conjecture for every n > k, k large | `BitGap`, `ExactMinimum (1/3)` | `Main` |
| `star_large`: the star bound for every n ≥ 4k, k large, with equality only for full stars | `ExactMinimum (1/3)` | `Above` |
| `star_many`: the star bound for every k and n ≥ 4k³ + 3k² | none | `Many` |
| `star_step`, `exact_step`: from n - k to n, every k | none | `Many`, `Above` |
| `low_gap`: the inequality for bits at biases in [.24, 1/4], the star with a uniform gap | none | `LowBox` |
| `stability`: near a family and not larger means equal, for all kinds with `Q` | none | `Stability` |

## Files

| File | Content |
|---|---|
| `Statement`, `Interface` | the statements; `Closed`, what the computation gives |
| `Zone`, `Gap` | the zone lemma (`InZone.le`, room 0 allowed), its uniform form (`InZone.gap`), lists as sets of indices |
| `Cube`, `Small` | a disjoint pair of sets hits two small families rarely, all degrees (`small_sets`, `small_gap`) |
| `Mean`, `Stable`, `Stability` | a sample reaches its mean with constant probability; the stability theorem |
| `Kinds` | `Q` for each kind and for every family of the conjecture (`Q_down`), examples, sizes |
| `NearTwo`, `TwoStable` | stability for n ≤ (2 + 10⁻⁷) k |
| `Transfer`, `Approx`, `Least`, `Below` | trials against sets for five given indices, least counts, assembly |
| `Three` | n = 3k |
| `Many` | one step up; the star bound for n ≥ 4k³ + 3k² |
| `LowBox`, `LowRuns`, `Data*`, `Run*`, `Tree*` | biases in [.24, 1/4]: two boxes with the published checker, written by `kernel/mklow.py` |
| `Dens` | fractions of the `k`-sets as sums of indicators |
| `Ball` | small balls for biases from 1/5 on, so that `Transfer` and `Approx` hold for n ≤ 5k |
| `Above` | n ≥ 4k |
| `Dual`, `Conj`, `Main` | duality, n = 2k, the mirror image n < 2k, the conjecture |
| `Final`, `../AKAll` | the final theorems |
| `Remarks` | short statements: the bound for bits, the complements of the `H_s`, full stars, the number `n_s`, numbers with two values, total 0, the mirror image; nothing uses them |
| `Printed`, `PrintedProof` | the conjecture as printed, written from the paper alone, and its derivation; the converse of `LargestBelow` |
| `AuditDefs`, `AuditHand`, `AuditAll` | print what `check.sh` compares |
| all others | the checker and the certificate below 3k: [CHECKER.md](CHECKER.md) |

## Choices in the formal proof

* **Two small families are rarely hit by a disjoint pair** (`Cube`, `Small`). `S` and `T` are drawn inside two disjoint sets of independent trials of probability t < 1/2, slightly above the densities; with probability at least 1/2 both are
  large enough. For trials the bound is an induction over the points: fourth moments of a small power of the operator, then doubling. So no spectral theory of the layers is needed, and there is no error term.
* **One shift of the numbers** makes the comparison of sets with trials hold for all index sets of at most five points at once (`Transfer`, `Approx`), so no indices have to be exchanged later.
* **n = 3k** (`Three`) does not use the theorem of Erdős, Ko and Rado: if the largest number with the k - 1 least others loses, then of two complementary k-sets in the rest exactly one wins, and exchanges keep a winning set winning, so both win.
* **Near n = 2k** (`NearTwo`) all constants are explicit: 2k < n ≤ (2 + 10⁻⁷)k.
* **The minimum** is stated as the smaller of two counts, with a case for each side of n = 5k/2 (`least`). Which of the two is smaller changes near n = 2.4125 k and n = 2.52996 k; this is not part of the theorems. At every bias one of the three admitted
  families is above the least by at least 1/200 (`third` in `Least`), so it is never the smallest.

## n ≥ 4k

1. **One step up** (Manickam and Miklós, 1988; Fan and Chen, Lemma 4.3). If the star bound holds for n - k numbers, it holds for n: a losing k-set leaves n - k numbers of
   positive total, so many winning sets are disjoint from it; count the pairs. With equality: then no two winning sets are disjoint, and each losing set is disjoint from exactly
   the least number, so by the same theorem for n - k the winning sets outside a losing set `{i} ∪ A` (`x i` the largest number, `A` the k - 1 others of least sum) are a star; two of
   its sets, one with its centre replaced by `i`, are disjoint. So Erdős–Ko–Rado is not needed.
2. The published theorem gives the star bound for 19k/6 ≤ n < 4k, so the step gives it for 25k/6 ≤ n < 5k, and for all larger n once 4k ≤ n < 25k/6 is known.
3. **4k ≤ n ≤ 25k/6**, that is biases in [.24, 1/4], is one box of the published checker (star zone only) and one source box, then the transfer and the stability theorem as below 3k.

   | box | biases | target | L₁ | nodes | ties | lookups |
   |---|---|---|---|---|---|---|
   | S00 (signed sums) | [.315, 1/3] | 1/4 | | 324 | 0 | 574 |
   | C00 | [.24, 1/4] | .25000001 | .4272 | 30,612 | 0 | 375,344 |

   S00 ends at 1/3 and uses the three rule, which the published search has only with a triple zone; so it has one, with s₁ = 1/1000, and lists in it are nonnegative with probability at least
   (99/100)(2/3)³ > 1/4 by Cantelli's inequality. The published checker is stated for biases from 1/4 on but needs only p(1 - p) ≥ 1/6; three short proofs are repeated with .24.
4. **n ≤ 4k/3** is the mirror image of n ≥ 4k', k' = n - k, and k' can be small. Then n ≥ k is large against k' and `star_many` applies. It is Frankl's proof (J. Combin. Theory Ser. B 103 (2013), 647-649, n ≥ (3/2)k³) with another
   last step: take the largest number and the k - 1 others of least sum; if they win, the whole star wins; if not, remove them, and the rest has positive total. If this stops after m ≥ 1 steps, the sets with one of m + 1 large
   numbers and k - 1 of the rest win. If it goes on for 2k steps, there are 2k numbers at least as large as all of the rest, c the least of them; a sum of k - 1 of the rest has mean ≥ 0 and is at most (k - 1)c, so it is at least
   -c with probability at least 1/k (Frankl finds two winning blocks in every partition instead). Both give at least twice a slightly smaller star.
