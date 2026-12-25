# The checker for biases in (1/3, 1/2)

The checker, its soundness and the certificate. The result is `AK.closed : AK.Closed` in `AK/ClosedAll.lean`: for every bias `p` in (1/3, 1/2) and every finite list of real weights, the centred sum is nonnegative with probability above
`low p + 2^-40`, or the list lies in the **zone** of an extremal family, that is, a few of its weights decide the event up to a small error (`InZone`; `AK/Zone.lean` handles these lists by hand).

## How it works

* **Boxes.** (1/3, 1/2) is cut into 30 intervals of biases and the single point 2/5, where the families change. A box is proved for all its biases at once, in integers: lengths and biases over `2^40`, probabilities over `2^16`.
* **Table.** For each box a table of lower bounds for the probability that a list has centred sum at least a given number, by that number and by the ratio of the norm to the largest weight. Every row follows from earlier rows (reveal the largest weight) or from a
  base row (Fourier analysis, or Cantelli's inequality). This is the table of `KSums/`, with one more reason for an entry: `g₀`, a number below `low p` on the whole box, is valid at offset 0 for all shorter lists, by induction on the number of weights.
* **Search.** A tree of cases over the largest weights, scaled so that the largest is 1 or -1 (the two first nodes). A case is a list of revealed weights in intervals (the head) and an interval for the squares of the rest. At a leaf the mean of the table's bounds over the
  outcomes of the head is above the target `T`, or the list is in a zone, or one of the rules below applies. `T` is above `low p` for all biases of the box (`AK/Target.lean`).
* **Ties.** Where outcomes of the head have offset exactly 0 for some weights of a node, halving never ends. There the offsets are kept as linear forms in a few variables, and a search of its own proves the bound for all their values; by scaling a cube and its faces suffice.

## Files

Used from the proof for `n > 3 k`, in `KSums/`: Interval, Sine, SineData, SineDataU, SineBig, BaseCheck, BaseSound, Checks, Search, Three, SearchSound, Tie, TieSound, TreeText.

| file | what |
|---|---|
| `AK/Tab.lean` | tables that may use `g₀` at offsets >= 0 (induction on the number of weights) |
| `AK/Find.lean` | the checker of the search |
| `AK/FindTie.lean`, `Five.lean`, `ZoneNum.lean`, `ZoneSum.lean`, `ZoneOff.lean`, `ZoneProb.lean`, `ZoneLeaf.lean` | soundness of lookups and ties, of the rule of five, of the zone leaf |
| `AK/FindSound.lean` | soundness of all leaves; `SB.run_ok`: a run proves its node |
| `AK/FindRoot.lean` | `SB.sound_of`: from the two first nodes to all lists of `n + 1` weights; `SB.all`: induction, all lists |
| `AK/Target.lean` | target and `g₀` against the claimed minimum, for a whole box, in integers |
| `AK/Boxes.lean` | `RunsG.box`: the checks of one box give `BoxOK`; `closed_of_chains`: boxes give `Closed` |
| `AK/Point.lean`, `PointSound.lean` | ties at the single bias 2/5, with rational forms; `PZ.tie` gives the problem of the main search |
| `AK/CertText.lean`, `PointText.lean` | elaborators for the short texts; not trusted, the kernel sees only the terms they make |
| `kernel/` | search and generator, see its README |
| `Cert/` | the certificate, written by `kernel/make.py` |

## Decisions

* Room `κ = 1/2^40` everywhere. The point 2/5 is a box of its own (`p₁ = ⌊2S/5⌋`, `p₂ = p₁ + 1`), with the hypothesis `p = 2/5`.
* Leaves: mean, zone, rule of five (positive weights, `p < 2/5`; elsewhere the search does not use it), tie, node proved elsewhere. The pair rule was left out: without it every box still closes, at almost the same cost.
* Why the point needs `AK/Point.lean`: heads such as six equal positive weights and one negative tie only at `p = 2/5`, and then the forms have coefficients 1/2, 3/2, 7/2 in good variables. In the weights themselves the coefficients are `-p`, `1 - p`,
  but the ties in six variables then take more than 15 times as many nodes. So the problem is solved in good variables (`PZ`) and carried over to the weights (`PZ.trans`).
* An offset that is exactly 0 must stay 0 in integers: `sclZ` rounds up properly, `+ 1` loses these.
* Lean is very slow when it unfolds `SS = 2^40` in a condition with `bif`: turn conditions into inequalities with `ble_iff` first, then `generalize SS`.

## Numbers

31 boxes, 21.0 million lookups in tables of 8.0 million entries, 338 files, about 67 minutes of one core; box by box in [BOXES.md](BOXES.md). A table entry costs about .2 ms, a lookup about .12 ms. The checker and its library, 50 files from source, take about two minutes.
`AK.closed` depends on `propext`, `Classical.choice` and `Quot.sound` only.
