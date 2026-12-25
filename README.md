# The Ahlswede–Khachatrian conjecture on fractional matchings for large k

Shrish Premkrishna · December 25, 2026

[Paper (PDF, 18 pages)](paper/ak.pdf) · [LaTeX source](paper/ak.tex) · [Lean proof](lean/README.md) · [Each statement and its Lean theorem](claims.md)

Take a family of k-element subsets of {1, …, n}. A perfect fractional matching gives each member a weight ≥ 0 such that every point gets total weight 1. How large can the family be if there is no such weighting? For 1 ≤ s ≤ k let n_s = ⌈ns/k⌉ − 1, and let H_s consist of all k-sets with at least s points among the first n_s. None of these families has a perfect fractional matching. Ahlswede and Khachatrian conjectured in 2003 that one of them is always largest.

**Theorem.** This is true for all sufficiently large k and all n > k.

The proof gives no value for "sufficiently large".

**The same question with sums.** Take n real numbers with nonnegative sum. How few of the sums of k of them can be nonnegative? The two answers add up to C(n, k). For large k and 2k < n < 4k we find this minimum with all cases of equality. In each case the nonnegative sums are those of the k-sets with certain numbers of points in a fixed set J:

| n | J | the sum is nonnegative if the k-set contains | optimal for large k, roughly |
|---|---|---|---|
| 2k < n < 3k | 2 points | none of them | n < 2.4125k |
| 2k < n < 5k/2 | 5 points | at least three | 2.4125k < n < 2.5k |
| 5k/2 < n < 3k | 5 points | at most one | 2.5k < n < 2.52996k |
| 2k < n < 3k | 3 points | at least two | 2.52996k < n < 3k, and n = 5k/2 |
| 3k < n < 4k | 3 points | none of them | n < 3.1479k |
| 3k ≤ n | 1 point | this point | n = 3k and n > 3.1479k |

The theorem is that the minimum is the smaller one of the two numbers in question, on each side of 5k/2 and of 3k. The decimal numbers are the places where the two numbers cross in the limit; they are only for orientation.

**What was known.** The article of Blinovsky from 2014 ([arXiv:1310.0989](https://arxiv.org/abs/1310.0989)) states a proof of the conjecture up to a finite number of cases. We have not checked it, and our proof does not use it. Other parts of the theorem are due to others, and most of them hold for all k:
- **n ≥ 4k, all k**: Fan and Chen ([arXiv:2611.41040](https://arxiv.org/abs/2611.41040)), who proved the conjecture of Manickam, Miklós and Singhi; also Iarovikova, Kupavskii and Tian ([arXiv:2612.08455](https://arxiv.org/abs/2612.08455)), and Wen and Lv ([arXiv:2612.12625](https://arxiv.org/abs/2612.12625)), who state it for this conjecture, for n ≥ 4k and n ≥ 4(n − k). Ai has a proof in Lean ([MMS_lean](https://github.com/lucienwang1009/MMS_lean)). We include a proof for large k, only so that nothing from outside is used.
- **n > 10k/3, all k**: Liu ([arXiv:2612.40513](https://arxiv.org/abs/2612.40513)).
- **Single n, all k**: k | n (Bier and Manickam 1987; Ahlswede and Khachatrian 2003); n = 2k + 1 (Alpern, Fokkink and Kikuta 2010) and n = 2k − 1 (Pelekis 2014), as accumulation games; (n − k) | n (Leong, Dimakis and Ho 2012), as distributed storage; n = 3k + 1 (Panorias and Theodori 2026, [doi:10.5281/zenodo.25251668](https://doi.org/10.5281/zenodo.25251668)).
- **k ≤ 7, all n**: Ahlswede and Khachatrian (2003, Section 6, Remark 1) for k = 2; Hartke and Stolee ([arXiv:1302.3636](https://arxiv.org/abs/1302.3636)) for 3 ≤ k ≤ 7, by computer.
- **n − k ≤ 6**: Jandhyala 2026 ([doi:10.5281/zenodo.25462262](https://doi.org/10.5281/zenodo.25462262)), as accumulation games, partly by computer.
- **3k < n < 4k, large k**: our earlier paper [nonnegative-k-sums-threshold](https://github.com/ShrishPremkrishna/nonnegative-k-sums-threshold), which is used here. For n near 2k and 3k: [nonnegative-k-sums](https://github.com/ShrishPremkrishna/nonnegative-k-sums).

So for large k the new range is 2k < n < 3k, without the unknown neighborhoods of its ends, and its mirror image 3k/2 < n < 2k. The four families there, with the places where they change, are what Csóka conjectured in 2015 for the limit problem ([arXiv:1505.06984](https://arxiv.org/abs/1505.06984), Figure 2). The paper has a table with dates and more references. We have not checked the proofs in the recent papers of others, and ours does not use them.

**The proof.** A random k-set is compared with independent biased bits. For bits with bias p between 1/3 and 1/2 we find the least probability that a centred weighted sum with coefficients of both signs is nonnegative, with a bound that is uniform in p. Near the four families this is proved by an argument, and everywhere else by a finite certificate. The programs that found the certificate are not trusted. Lean's kernel checks it, and that a correct check implies the inequality is a theorem in Lean. A stability theorem then passes from nearly optimal to optimal. Except for n close to 2k, it treats all these families by one argument, and what it needs is exactly the definition of n_s in the conjecture.

**What is formal.** Lean proves the following. The statements are in [AK/Statement.lean](lean/AK/Statement.lean) and [KSums/Statement.lean](lean/KSums/Statement.lean), without proofs.

| Result in the paper | Lean statement | Lean theorem |
|---|---|---|
| Theorem 1.1, the conjecture for large k | `AKLarge` | `akLargeAll` |
| Theorem 1.2, the minimum for 2k < n < 4k | `ExactTwoFour` | `exactTwoFourAll` |
| Theorem 1.3, the largest families for 2k < n < 3k are complements of those in the table above | `LargestBelow` | `largestBelowAll`, `largest_converse` |
| Theorem 1.4, the inequality for bits | `BitGap` | `bitGapAll` |
| Theorem 1.5, stability | `Stability` | `stable` |
| Theorem 1.6, n ≥ 4k for large k | `StarLarge` | `starLarge`, `star_least` |

The conjecture has also been written in Lean a second time, by a separate session of one of the AI systems, which had not worked on the proof, from the paper of 2003 alone ([AK/Printed.lean](lean/AK/Printed.lean)), and `conj1_large` derives it for large k. Some shorter statements of the paper, among them the lower bound for bits without the uniform gap and the complements of the families H_s, are in [AK/Remarks.lean](lean/AK/Remarks.lean).

The axioms are the three standard ones, `native_decide` is not used, and no result from the literature is assumed. The whole check from the sources took 38 minutes on a laptop with an M4 Pro processor, three files at a time. Two more proof checkers, con-leche and nanoda, accept the theorems; this took 91 minutes. How to run it: [lean/README.md](lean/README.md).

**What is open.** How large k has to be, and the conjecture for each single k ≥ 8.

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the programs, the certificate and the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive. In particular, Chinese databases could not be searched.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). `python3 check.py` compares the numbers in the paper with the Lean files. The code in `lean` and `check.py` are under the [MIT license](lean/LICENSE).
