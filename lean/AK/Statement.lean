import KSums.Statement
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# The exact number of nonnegative `k`-sums for `2 k < n < 4 k`, and the conjecture of Ahlswede and Khachatrian: statements only

`n` real numbers of nonnegative total are given. How few of the `k`-subsets can have a nonnegative sum? Between `2 k` and `3 k` the
answer for large `k` is the least of the sizes of four families, each given by the number of points of a `k`-set in a fixed set `J`
of two, three or five indices. `KSums/Statement.lean` has the same for `3 k < n < 4 k`, with two families.

The complement of the family of losing sets turns this into the largest family of `k`-sets without a perfect fractional matching,
the subject of the conjecture (R. Ahlswede and L. H. Khachatrian, Cone dependence — a basic combinatorial concept, 2003).
-/

namespace AK

open Finset KSums

variable {n : ℕ}

/-! ### The families -/

/-- A kind of family: the size `j` of the set `J`, and the numbers `R` of points of `J` with which a set wins. -/
structure Kind where
  j : ℕ
  R : Finset ℕ
  deriving DecidableEq

/-- The `k`-sets with `r` points in `J` for some `r` in `R`. -/
def fam (k : ℕ) (R : Finset ℕ) (J : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun S => #(S ∩ J) ∈ R

/-- At least two of three points. -/
def kT : Kind := ⟨3, {2, 3}⟩
/-- At most one of five points. -/
def kM : Kind := ⟨5, {0, 1}⟩
/-- At least three of five points. -/
def kP : Kind := ⟨5, {3, 4, 5}⟩
/-- Neither of two points. -/
def kZ : Kind := ⟨2, {0}⟩
/-- The star: a given point. -/
def kS : Kind := ⟨1, {1}⟩
/-- None of three points. -/
def kA : Kind := ⟨3, {0}⟩

/-- The sizes of the six families. -/
def cT (n k : ℕ) : ℕ := 3 * (n - 3).choose (k - 2) + (n - 3).choose (k - 3)
@[inherit_doc cT] def cM (n k : ℕ) : ℕ := (n - 5).choose k + 5 * (n - 5).choose (k - 1)
@[inherit_doc cT] def cP (n k : ℕ) : ℕ := 10 * (n - 5).choose (k - 3) + 5 * (n - 5).choose (k - 4) + (n - 5).choose (k - 5)
@[inherit_doc cT] def cZ (n k : ℕ) : ℕ := (n - 2).choose k
@[inherit_doc cT] def cS (n k : ℕ) : ℕ := (n - 1).choose (k - 1)
@[inherit_doc cT] def cA (n k : ℕ) : ℕ := (n - 3).choose k

/-- The kinds among which the least families of nonnegative `k`-sums are found, for `2 k < n < 4 k`. Each of them occurs (`ExactAt`); other kinds can occur too, but
never with the least number. -/
def admitted (n k : ℕ) : Finset Kind :=
  if 3 * k < n then {kS, kA} else if n = 3 * k then {kS}
  else if 5 * k < 2 * n then {kT, kM, kZ} else if 2 * n = 5 * k then {kT, kZ} else {kT, kP, kZ}

/-- The claimed minimum. -/
def least (n k : ℕ) : ℕ :=
  if 3 * k < n then min (cS n k) (cA n k) else if n = 3 * k then cS n k
  else if 5 * k < 2 * n then min (cT n k) (cM n k) else if 2 * n = 5 * k then cT n k else min (cP n k) (cZ n k)

/-- The exact minimum for one `n` and one `k`: no list of nonnegative total has fewer than `least n k` nonnegative `k`-sums; if a
list has exactly that many, its nonnegative `k`-sums are one of the admitted families; and for every set `J` of the right size every
admitted family is that of some list. -/
def ExactAt (n k : ℕ) : Prop :=
  (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → least n k ≤ #(wins k x)) ∧
  (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → #(wins k x) = least n k →
    ∃ τ ∈ admitted n k, ∃ J : Finset (Fin n), #J = τ.j ∧ wins k x = fam k τ.R J) ∧
  (∀ τ ∈ admitted n k, ∀ J : Finset (Fin n), #J = τ.j → ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ wins k x = fam k τ.R J) ∧
  ∃ τ ∈ admitted n k, ∀ J : Finset (Fin n), #J = τ.j → #(fam k τ.R J) = least n k

/-- **The exact minimum below three blocks**, for all large `k`. -/
def ExactBelow : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 3 * k → ExactAt n k

/-- **The exact minimum between two and four blocks**, for all large `k`. -/
def ExactTwoFour : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 4 * k → ExactAt n k

/-! ### Stability -/

/-- The condition on the losing sizes `e`, for every winning size `d`; `l = j - d` points of `J` are outside a winning pattern, and
`(k - e) / (n - j - k + d)` is the sampling fraction. -/
def Kind.Q (τ : Kind) (n k : ℕ) : Prop :=
  ∀ d ∈ τ.R, d ≤ τ.j →
    (∃ e ∉ τ.R, e ≤ τ.j - d ∧ (e = τ.j - d ∨ ((k - e : ℝ) / (n - τ.j - k + d)) * (τ.j - d : ℕ) ≤ e)) ∧
    ∃ e ∉ τ.R, e ≤ τ.j - d ∧ (e : ℝ) ≤ ((k - e : ℝ) / (n - τ.j - k + d)) * (τ.j - d : ℕ)

/-- **Stability**: for `n / k` between `2 + ε` and `1 / ε`, and all kinds with at most `j₀` points in `J` that satisfy `Q`. If the nonnegative `k`-sums of a list of
nonnegative total are not more than the members of a family, and miss few of them, then they are that family. All kinds in `admitted` satisfy `Q` for `k ≥ 6`
(`AK.admitted_Q`). -/
def Stability : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ j₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, (2 + ε) * k ≤ n → ε * n ≤ k → ∀ τ : Kind, τ.j ≤ j₀ → τ.Q n k →
    ∀ J : Finset (Fin n), #J = τ.j → ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → #(wins k x) ≤ #(fam k τ.R J) →
      (#(fam k τ.R J \ wins k x) : ℝ) ≤ η * n.choose k → wins k x = fam k τ.R J

/-! ### The inequality for independent trials -/

/-- The probability that the number of successes in `j` trials belongs to `R`. -/
noncomputable def Kind.prob (τ : Kind) (p : ℝ) : ℝ := ∑ r ∈ τ.R, (τ.j.choose r : ℝ) * p ^ r * (1 - p) ^ (τ.j - r)

/-- The kinds that occur at the bias `p` in `(1/3, 1/2)`. -/
noncomputable def admittedAt (p : ℝ) : Finset Kind := if p < 2 / 5 then {kT, kM, kZ} else if p = 2 / 5 then {kT, kZ} else {kT, kP, kZ}

/-- The least of their probabilities. -/
noncomputable def low (p : ℝ) : ℝ :=
  if p < 2 / 5 then min (kT.prob p) (kM.prob p) else if p = 2 / 5 then kT.prob p else min (kP.prob p) (kZ.prob p)

/-- **The inequality for bits**, with equality only near the families: for biases in `(1/3, 1/2)`, a signed halfspace through the mean
has probability at least `low p` (`AK.low_le_half`), and if its probability is close to `low p` then it is close to an admitted family. The gap `γ`
depends neither on the bias nor on the list. The theorems below three blocks are proved from it, and it is proved by a computation
(`AK.bitGapAll`). -/
def BitGap : Prop :=
  ∀ δ > 0, ∃ γ > 0, ∀ p : ℝ, 1 / 3 < p → p < 1 / 2 → ∀ (m : ℕ) (a : Fin m → ℝ), prodP p (Half p a) < low p + γ →
    ∃ τ ∈ admittedAt p, ∃ J : Finset (Fin m), #J = τ.j ∧ prodP p (fun B => ¬(Half p a B ↔ #(B ∩ J) ∈ τ.R)) ≤ δ

/-! ### The conjecture of Ahlswede and Khachatrian -/

/-- A family of sets has a perfect fractional matching: nonnegative weights on its members give every point total weight 1. In the
words of the conjecture: the all-ones vector is in the cone of the 0-1 vectors of the family. -/
def Matched (F : Finset (Finset (Fin n))) : Prop :=
  ∃ w : Finset (Fin n) → ℝ, (∀ E ∈ F, 0 ≤ w E) ∧ ∀ i, ∑ E ∈ F with i ∈ E, w E = 1

/-- The number `n_s = ⌈n s / k⌉ - 1`. -/
def side (n k s : ℕ) : ℕ := ⌈(n * s / k : ℚ)⌉₊ - 1

/-- The family `H_s`: the `k`-sets with at least `s` points among the first `n_s`. -/
def famH (n k s : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun E : Finset (Fin n) => s ≤ #(E.filter fun i : Fin n => (i : ℕ) < side n k s)

/-- The conjecture for one `n` and one `k`: the largest families of `k`-sets without a perfect fractional matching have as many
members as the largest `H_s`, `1 ≤ s ≤ k`. -/
def AKAt (n k : ℕ) : Prop :=
  IsGreatest {c | ∃ F ⊆ powersetCard k (univ : Finset (Fin n)), ¬Matched F ∧ #F = c} ((Icc 1 k).sup fun s => #(famH n k s))

/-- **The conjecture of Ahlswede and Khachatrian** (2003), for every `k`. This is not proved here; `AKLarge` is. -/
def AKConjecture : Prop := ∀ k n : ℕ, 1 ≤ k → k < n → AKAt n k

/-- **The conjecture for all large `k`**, with every `n`. -/
def AKLarge : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, k < n → AKAt n k

/-- The conjecture for all large `k` and `4 k / 3 < n < 4 k`. -/
def AKMiddle : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 4 * k < 3 * n → n < 4 * k → AKAt n k

/-- The star bound for `n` numbers, and equality only for full stars. -/
def StarExact (n k : ℕ) : Prop := ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i →
  (n - 1).choose (k - 1) ≤ #(wins k x) ∧ (#(wins k x) = (n - 1).choose (k - 1) → ∃ i, wins k x = KSums.star k i)

/-- **The star bound for `n ≥ 4 k`** and all large `k`, with equality only for full stars. For all `k` this is the theorem of L. Fan and Y. Chen
(arXiv:2611.41040), which proves the conjecture of Manickam, Miklós and Singhi; it is not used here. That a star attains the bound: `AK.star_least`. -/
def StarLarge : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 4 * k ≤ n → StarExact n k

/-- For `2 k < n < 3 k` and large `k` every largest family without a perfect fractional matching is the complement of an admitted family. The converse, for the
admitted families with the least number of members, is `AK.largest_converse`. -/
def LargestBelow : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 3 * k → ∀ F ⊆ powersetCard k (univ : Finset (Fin n)), ¬Matched F →
    #F = (Icc 1 k).sup (fun s => #(famH n k s)) →
      ∃ τ ∈ admitted n k, ∃ J : Finset (Fin n), #J = τ.j ∧ F = powersetCard k univ \ fam k τ.R J

end AK
