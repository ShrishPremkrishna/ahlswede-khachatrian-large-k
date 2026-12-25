# Each statement of the paper and its Lean theorem

Names are in the namespace `AK`, in `lean/AK/`, unless they begin with `KSums`. The theorems in the first table have no hypotheses beyond those in the sentence. In the last table a Lean statement may have an earlier part as a hypothesis, and the final theorems discharge all of them. `check.py` tests that every name exists.
Rows marked (C) use the certificate for biases in (1/3, 1/2), rows marked (K) the published proof for 3k < n < 4k with its own certificate, rows marked (L) the two small computations for biases in [0.24, 1/4]. All others are proved without a certificate.

## Theorems

| Sentence in the paper | Lean | File | |
|---|---|---|---|
| Theorem 1.1: there is a K such that for all k ≥ K and all n > k the largest families of k-sets without a perfect fractional matching have max \|H_s\| members, 1 ≤ s ≤ k | `akLargeAll : AKLarge` | `AKAll` | (C) (K) (L) |
| Theorem 1.2: for all k ≥ K and 2k < n < 4k the smallest size of W_k(x) is (1.3); if W_k(x) has this size, it is a family of an admitted kind; every family of an admitted kind is some W_k(x) | `exactTwoFourAll : ExactTwoFour` | `AKAll` | (C) (K) |
| Theorem 1.3, "only if": for all k ≥ K and 2k < n < 3k a largest family without a perfect fractional matching is the complement of a family of an admitted kind. Lean says "with max \|H_s\| members"; for large k this is c(n, k) by `akLargeAll` | `largestBelowAll : LargestBelow` | `AKAll` | (C) |
| Theorem 1.3, "if": if the complement of a family of an admitted kind has c(n, k) members, it has no perfect fractional matching. Lean says "if the family has the least size (1.3)", and that the complement then has max \|H_s\| members | `largest_converse` | `PrintedProof` | (C) (K) (L) |
| Theorem 1.1 in the words of 2003: 0-1 vectors, cone independence, the printed formula for \|H_s\| (Section 9), for all k ≥ K and all n > k | `Printed.conj1_large : Printed.Conj1Large`; for each single n and k `Printed.conj1_of_AKAt` | `Printed`, `PrintedProof` | (C) (K) (L) |
| Theorem 1.4: for every δ > 0 there is a γ > 0, the same for all p in (1/3, 1/2) and all finite real a, such that Pr(X_a ≥ 0) < g(p) + γ implies that the event is within δ of one of an admitted kind | `bitGapAll : BitGap` | `AKAll` | (C) |
| Theorem 1.5, stability | `stable : Stability` | `Final` | |
| Theorem 1.6 (Fan and Chen, for all k), here for large k: m(n, k) ≥ C(n − 1, k − 1) for n ≥ 4k, with equality only for stars | `starLarge : StarLarge` | `Final` | (K) (L) |
| Theorem 1.6: m(n, k) = C(n − 1, k − 1), that is, the bound is attained; for all k ≥ 1 and n > k every star is some W_k(x), and it has this size | `star_least`; `star_attained`, `card_star` | `Remarks` | (K) (L); none |
| Proposition 8.1: n = 3k, every k ≥ 1 | `exactThree` | `Final` | |

## Sentences of the introduction

| Sentence | Lean | |
|---|---|---|
| H_s has no perfect fractional matching | `famH_unmatched` | |
| The numbers of members in Table 1 | `card_P`, `card_M` for k ≥ 5; `card_T`, `card_A` for k ≥ 3; `card_Z` for k ≥ 2; `card_S` | |
| The inequality (1.4), Pr(X_a ≥ 0) ≥ g(p) for 1/3 < p < 1/2 and all finite real a | `low_le_half` | (C) |
| The remark on n_s after Theorem 1.5: for n ≥ 2k and j < n − k the kind "at most s − 1 of j points" satisfies (Q) if and only if ns ≤ (j + 1)k; it comes from equal negative numbers on J, and equal numbers elsewhere, of sum zero, only if jk < ns, assuming that some k-set has exactly s points in J; if n_s < n − k, it is the only j < n − k with both properties | `Q_iff`; `card_lt_of_wins`; `side_iff_Q` | |
| Five equal numbers near n = 5k/2, all others equal, sum zero. Negative: a k-set wins with at most two of the five at n = 5k/2, with at most one for 5k/2 < n < 3k. Positive: with at least two at n = 5k/2, with at least three for 2k < n < 5k/2 | `five_neg`, `five_pos`; for sets J of any size `wins_neg`, `wins_pos` | |
| The third admitted kind never has the smallest probability | `low_le_prob` | |
| The digits of the two crossings, and the figure | not in Lean; the text says "only for orientation"; `check.py` | |
| Which of the two numbers in (1.3) is the smaller one | not claimed | |
| All comparisons with the results of others | credited in the text, not claimed | |

## The proof

| Place in the paper | Lean | File | |
|---|---|---|---|
| Lemma 3.1, duality | `not_matched`, `exists_signs` | `Dual` | |
| Section 3, W_k(x̄) ⊆ W_k(x), and m(n, k) is also the minimum over x with sum zero | `wins_centred`, `least_total_zero` | `Remarks` | |
| (1.2), the sizes add up to C(n, k) | `unmatched_losers`, `losers_card`; used inside `ak_of_enough` | `Conj` | |
| (3.1), n_s is the only j with jk < ns ≤ (j + 1)k; n_s ≥ 1 | `side_iff`, `side_unique`; `side_pos` | `Conj`, `Remarks` | |
| Lemma 3.2 (i): the complement of H_s is some W_k(x), sum zero | `compl_famH_wins` | `Remarks` | |
| Lemma 3.2 (ii): at most s − 1 points in [n_s]; more than k − s points outside, and their number | `compl_famH_few`, `compl_famH_many` | `Remarks` | |
| Lemma 3.2 (iii): the admitted kinds, and stars for all n > k, are complements of some H_s up to a permutation | `admitted_compl`, `star_compl` | `Remarks` | |
| Every family of an admitted kind is some W_k(x) | `occurs` | `Kinds` | |
| The conjecture says that some complement of an H_s has the least size m(n, k) | `ak_iff` | `Remarks` | |
| (3.2), a star or an admitted kind of least size gives the conjecture | `enough_of_exact`, `enough_star`, `ak_of_enough` | `Main`, `Conj` | |
| Lemma 3.3, from n − k to k | `ak_mirror`; in the main proof `enough_mirror` | `Remarks`, `Conj` | |
| Lemma 4.1 (i), (ii), (iii), condition (Q) | `Q_iff`, `Q_side`; `Q_Z`, `Q_M`, `Q_A`; `Q_S`, `Q_T`, `Q_P`; all admitted kinds for k ≥ 6: `admitted_Q` | `Remarks`, `Kinds`, `PrintedProof` | |
| Lemma 4.2: fourth moments, (4.1), (4.2), sets of fixed size | `four`, `chain`, `corr`, `small_sets` | `Cube`, `Small` | |
| The conclusion from Lemma 4.2 in the proof of Theorem 1.5 | `small_gap` | `Small` | |
| Lemma 4.3 | `reach`; second part `below_mean` | `Mean`, `NearTwo` | |
| The choice of E, (4.4) | `exists_E` | `Stable` | |
| Proposition 4.4, near n = 2k | `near_two` | `TwoStable` | |
| Proposition 5.1, k-sets and independent bits | `transfer5`, with `part11_low` | `Transfer`, `Ball` | |
| Fractions of the k-sets in a family tend to f_τ | `fam_dens` | `Approx` | |
| Lemma 5.2 | `third`, `least_le` | `Least` | |
| Theorem 1.2 for 2k < n < 3k, sum zero, then nonnegative sum | `zero_below`, `exactBelow` | `Below` | from Theorem 1.4 |
| Theorem 1.3 from Theorem 1.2 | `largestBelow` | `Main` | |
| Proposition 6.1, zones | `InZone.gap`, `InZone.le` | `Zone`, `Gap` | |
| Proposition 6.2 | `closed : Closed` | `ClosedAll` | (C) |
| Theorem 1.4 from the two propositions | `bitGap_of_closed` | `Gap` | |
| Section 7, the table and the number g₀ | `TabOkG.sound`, `TabOkG.valid` | `Tab` | |
| Section 7, induction on the number of coefficients | `SB.sound_of`, `SB.all` | `FindRoot` | |
| Section 7, targets | `tgt_ok`, `low_ok` | `Target` | |
| Section 7, beyond the last column | `farV_le`, `cant_far` | `FindTie` | |
| Section 7, ends of branches | `SB.leaf_ok`, `SB.run_ok`; zone `zone_ok`; rule of five `five_ok` | `FindSound`, `ZoneLeaf` | |
| Lemma 7.1 and the rule of five | `five_pairs`, `five_pr` | `Five` | |
| Ties | `PB.run_ok`; at 2/5 `PZ.run_ok`, `PZ.tie` | `FindTie`, `PointSound` | |
| The intervals cover (1/3, 1/2) | `RunsG.box`, `closed_of_chains`, `chain0`, `chain1`, `chain2` | `Boxes`, `ClosedAll` | (C) |
| Proposition 8.2, from n − k to n | `star_step`; with uniqueness `exact_step` | `Many`, `Above` | |
| Biases in [0.24, 1/4]. Lean does not state that a_i > 0. This follows for small δ: if a_i ≤ 0, the event is at least as probable for B_i = 0 as for B_i = 1, so its probability is at least 1 − δ | `low_gap`, with `source_low` | `LowBox` | (L) |
| Star bound for 19k/6 ≤ n < 4k; for 4k ≤ n ≤ 25k/6; for all n ≥ 4k | `star_below`; `star_near`; `star_large` | `Above` | (K); (L); both |
| Proposition 8.3, n ≥ 4k³ + 3k² | `star_many` | `Many` | |
| Theorem 1.2 for 3k < n < 4k | `exact_above`, from `KSums.exactMinimum` | `Main` | (K) |
| n = 2k | `half_wins`, `enough_two` | `Conj` | |
| Proof of Theorem 1.1 | `akLarge` | `Main` | |

Steps inside a proof of the paper that have no name in Lean are not claimed on their own. Table 2 and Section 10 are about the results of others and about open questions. The numbers of nodes, table entries and homogeneous problems describe the data of the certificate; `check.py` compares them with the files in `lean`.
