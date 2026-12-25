import AK.Statement
import AK.Printed

/-!
The final theorems and the short statements of `AK/Remarks.lean`, stated from `AK/Statement.lean` alone (which uses `KSums/Statement.lean`),
and the conjecture as printed, from `AK/Printed.lean`. For an independent kernel (`second-kernel.sh`): it accepts the proof only
if it proves exactly these statements. This file is not part of the proof.
-/

theorem AK.starLarge : AK.StarLarge := sorry
theorem AK.exactThree : ∀ k ≥ 1, AK.ExactAt (3 * k) k := sorry
theorem AK.stable : AK.Stability := sorry
theorem AK.bitGapAll : AK.BitGap := sorry
theorem AK.exactTwoFourAll : AK.ExactTwoFour := sorry
theorem AK.largestBelowAll : AK.LargestBelow := sorry
theorem AK.akLargeAll : AK.AKLarge := sorry

/-! The short statements of `AK/Remarks.lean`. -/

namespace AK

open Finset KSums

theorem low_le_half (p : ℝ) (h1 : 1 / 3 < p) (h2 : p < 1 / 2) (m : ℕ) (a : Fin m → ℝ) : low p ≤ prodP p (Half p a) := sorry

variable {n k : ℕ}

theorem side_pos (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) : 1 ≤ side n k s := sorry

theorem side_unique (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) : j = side n k s ↔ j * k < n * s ∧ n * s ≤ (j + 1) * k := sorry

theorem compl_famH_few (s : ℕ) : powersetCard k (univ : Finset (Fin n)) \ famH n k s = fam k (range s) (univ.filter fun i : Fin n => (i : ℕ) < side n k s) := sorry

theorem compl_famH_many (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    (powersetCard k (univ : Finset (Fin n)) \ famH n k s =
      (powersetCard k univ).filter fun E => k - s < #(E ∩ univ.filter fun i : Fin n => side n k s ≤ (i : ℕ))) ∧
    IsLeast {j : ℕ | n * (k - s) < j * k} #(univ.filter fun i : Fin n => side n k s ≤ (i : ℕ)) := sorry

theorem compl_famH_wins (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ powersetCard k univ \ famH n k s = wins k x := sorry

theorem admitted_compl (hk : 1 ≤ k) (h2 : 2 * k < n) (h4 : n < 4 * k) {τ : Kind} (hτ : τ ∈ admitted n k) {J : Finset (Fin n)} (hJ : #J = τ.j) :
    ∃ s ∈ Icc 1 k, ∃ σ : Equiv.Perm (Fin n), (fam k τ.R J).image (fun E => E.map σ.toEmbedding) = powersetCard k univ \ famH n k s := sorry

theorem star_compl (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    ∃ s ∈ Icc 1 k, ∃ σ : Equiv.Perm (Fin n), (KSums.star k i).image (fun E => E.map σ.toEmbedding) = powersetCard k univ \ famH n k s := sorry

theorem star_attained (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) : ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = KSums.star k i := sorry

theorem card_star (hk : 1 ≤ k) (i : Fin n) : #(KSums.star k i) = (n - 1).choose (k - 1) := sorry

theorem star_least : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 4 * k ≤ n → IsLeast {c | ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = c} ((n - 1).choose (k - 1)) := sorry

theorem Q_side (h2 : 2 * k ≤ n) (hk : 1 ≤ k) {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (h : side n k s < n - k) : (⟨side n k s, range s⟩ : Kind).Q n k := sorry

theorem Q_iff (h2 : 2 * k ≤ n) {s j : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hj : j < n - k) : (⟨j, range s⟩ : Kind).Q n k ↔ n * s ≤ (j + 1) * k := sorry

theorem side_iff_Q (h2 : 2 * k ≤ n) {s j : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hj : j < n - k) :
    j = side n k s ↔ (⟨j, range s⟩ : Kind).Q n k ∧ j * k < n * s := sorry

theorem card_lt_of_wins {s : ℕ} {J : Finset (Fin n)} (hsk : s ≤ k) (hsJ : s ≤ #J) (hJ : k - s ≤ n - #J) {c d : ℝ} (hc : 0 < c)
    (h0 : ∑ i, (if i ∈ J then -c else d) = 0) (hw : wins k (fun i => if i ∈ J then -c else d) = fam k (range s) J) : #J * k < n * s := sorry

theorem wins_neg (hn : 1 ≤ n) (J : Finset (Fin n)) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then -c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    0 ≤ ∑ i ∈ E, (if i ∈ J then -c else d) ↔ #(E ∩ J) * n ≤ k * #J := sorry

theorem wins_pos (hn : 1 ≤ n) (J : Finset (Fin n)) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    0 ≤ ∑ i ∈ E, (if i ∈ J then c else d) ↔ k * #J ≤ #(E ∩ J) * n := sorry

theorem five_neg {J : Finset (Fin n)} (hJ : #J = 5) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then -c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    (2 * n = 5 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then -c else d) ↔ #(E ∩ J) ≤ 2)) ∧
    (5 * k < 2 * n → 2 * n < 6 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then -c else d) ↔ #(E ∩ J) ≤ 1)) := sorry

theorem five_pos {J : Finset (Fin n)} (hJ : #J = 5) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    (2 * n = 5 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then c else d) ↔ 2 ≤ #(E ∩ J))) ∧
    (4 * k < 2 * n → 2 * n < 5 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then c else d) ↔ 3 ≤ #(E ∩ J))) := sorry

theorem wins_centred (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ i, (x i - (∑ j, x j) / n) = 0 ∧ (0 ≤ ∑ i, x i → wins k (fun i => x i - (∑ j, x j) / n) ⊆ wins k x) := sorry

theorem least_total_zero (hn : 1 ≤ n) (m : ℕ) :
    IsLeast {c | ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ #(wins k x) = c} m ↔ IsLeast {c | ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = c} m := sorry

theorem ak_iff (hk : 1 ≤ k) (hkn : k < n) :
    AKAt n k ↔ ∃ s ∈ Icc 1 k, ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(powersetCard k (univ : Finset (Fin n)) \ famH n k s) ≤ #(wins k x) := sorry

theorem ak_mirror (hk : 1 ≤ k) (hkn : k < n) (h2 : n ≤ 2 * k) (h : AKAt n (n - k)) : AKAt n k := sorry

/-! `AK/PrintedProof.lean`. -/

theorem largest_converse : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 3 * k → ∀ τ ∈ admitted n k, ∀ J : Finset (Fin n), #J = τ.j → #(fam k τ.R J) = least n k →
    ¬Matched (powersetCard k univ \ fam k τ.R J) ∧ #(powersetCard k univ \ fam k τ.R J) = (Icc 1 k).sup fun s => #(famH n k s) := sorry

theorem admitted_Q {n k : ℕ} (hk : 6 ≤ k) (h2 : 2 * k < n) (h4 : n < 4 * k) : ∀ τ ∈ admitted n k, τ.Q n k := sorry

end AK

theorem Printed.conj1_of_AKAt {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : AK.AKAt n k) : Printed.Conj1 n k := sorry
theorem Printed.conj1_large : Printed.Conj1Large := sorry
