import AK.Conj
import AK.Three
import AK.Below
import AK.Above

/-!
# The theorems between two and four blocks, and the conjecture for all large `k`

`BitGap` is the inequality for bits below three blocks, `ExactMinimum (1/3)` the published theorem above three blocks. The range `n ≥ 4 k` comes
from the latter (`AK/Above`); its mirror image `n ≤ 4 k / 3` has a second parameter `n - k` that can be small, and then `n` is large against it (`star_many`).
-/

namespace AK

open Finset hiding dens
open Real KSums

lemma star_eq {n : ℕ} (k : ℕ) (i : Fin n) : KSums.star k i = fam k kS.R {i} := by
  unfold KSums.star fam
  refine filter_congr fun S _ => ?_
  by_cases h : i ∈ S <;> simp [kS, h]

lemma avoid_fam {n : ℕ} (k : ℕ) (J : Finset (Fin n)) : avoid k J = fam k kA.R J := by
  unfold avoid fam
  refine filter_congr fun S _ => ?_
  rw [disjoint_comm, disjoint_iff_inter_eq_empty]; simp [kA]

/-- The published theorem in the form used here. -/
lemma exact_above (hA : ExactMinimum (1 / 3)) : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 3 * k < n → n < 4 * k → ExactAt n k := by
  obtain ⟨K, H⟩ := hA
  refine ⟨K + 3, fun k hk n h3 h4 => ?_⟩
  obtain ⟨-, -, H⟩ := H k (by omega) n h4 (by have : (3 * k : ℝ) < n := by exact_mod_cast h3
                                              linarith)
  have hl : least n k = minCount n k := by unfold least; rw [ite_eq_left h3]; rfl
  have ha : admitted n k = {kS, kA} := by unfold admitted; rw [ite_eq_left h3]
  rw [ExactAt, hl]
  refine ⟨fun x hx => (H x hx).1, fun x hx he => ?_, fun τ hτ J hJ => ?_, ?_⟩
  · rcases (H x hx).2 he with ⟨i, e⟩ | ⟨J, hJ, e⟩
    · exact ⟨kS, by simp [ha], {i}, by simp [kS], e.trans (star_eq k i)⟩
    · exact ⟨kA, by simp [ha], J, hJ, e.trans (avoid_fam k J)⟩
  · obtain ⟨x, s, w⟩ := occurs (by omega) (by omega) hτ hJ
    exact ⟨x, s.ge, w⟩
  · unfold minCount
    rcases le_total ((n - 1).choose (k - 1)) ((n - 3).choose k) with h | h
    · exact ⟨kS, by simp [ha], fun J hJ => by rw [min_eq_left h, card_S (by omega) hJ]; rfl⟩
    · exact ⟨kA, by simp [ha], fun J hJ => by rw [min_eq_right h, card_A (by omega) hJ]; rfl⟩

/-- **The exact minimum for all `2 k < n < 4 k`** and all large `k`. -/
theorem exactTwoFour (hA : ExactMinimum (1 / 3)) (hB : BitGap) : ExactTwoFour := by
  obtain ⟨K₁, H1⟩ := exact_above hA
  obtain ⟨K₂, H2⟩ := exactBelow hB
  refine ⟨K₁ + K₂ + 1, fun k hk n h2 h4 => ?_⟩
  rcases lt_trichotomy n (3 * k) with h | h | h
  · exact H2 k (by omega) n h2 h
  · exact exact_three (by omega) h
  · exact H1 k (by omega) n h h4

/-- The exact minimum gives the conjecture for the same `n` and `k`. -/
lemma enough_of_exact {n k : ℕ} (hk : 5 ≤ k) (h2 : 2 * k < n) (h4 : n < 4 * k) (h : ExactAt n k) : Enough n k := by
  obtain ⟨h1, -, -, τ, hτ, hc⟩ := h
  have H : ∀ J : Finset (Fin n), #J = τ.j → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(fam k τ.R J) ≤ #(wins k x) := fun J hJ x hx => by
    rw [hc J hJ]; exact h1 x hx.ge
  have S : τ = kS → Enough n k := fun e => by
    subst e
    exact enough_up (r := 0) (j := 1) (R := kS.R) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) (fun d hd => by interval_cases d <;> simp [kS]) H
  have T : n < 3 * k → τ = kT → Enough n k := fun h3 e => by
    subst e
    exact enough_up (r := 1) (j := 3) (R := kT.R) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun d hd => by interval_cases d <;> simp [kT]) H
  have Z : n ≤ 3 * k → τ = kZ → Enough n k := fun h3 e => by
    subst e
    exact enough_down (s := 1) (j := 2) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) H
  unfold admitted at hτ
  split_ifs at hτ with c1 c2 c3 c4 <;> simp only [mem_insert, mem_singleton] at hτ
  · rcases hτ with e | e
    · exact S e
    · subst e
      exact enough_down (s := 1) (j := 3) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) H
  · exact S hτ
  · rcases hτ with e | e | e
    · exact T (by omega) e
    · subst e
      exact enough_down (s := 2) (j := 5) (by omega) (by omega) (by norm_num) (by omega) (by omega) (by omega) H
    · exact Z (by omega) e
  · rcases hτ with e | e
    · exact T (by omega) e
    · exact Z (by omega) e
  · rcases hτ with e | e | e
    · exact T (by omega) e
    · subst e
      exact enough_up (r := 2) (j := 5) (R := kP.R) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) (fun d hd => by interval_cases d <;> simp [kP]) H
    · exact Z (by omega) e

lemma enough_middle (hA : ExactMinimum (1 / 3)) (hB : BitGap) : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 4 * k < 3 * n → n < 4 * k → Enough n k := by
  obtain ⟨K, H⟩ := exactTwoFour hA hB
  refine ⟨3 * (K + 5), fun k hk n h1 h2 => ?_⟩
  rcases lt_trichotomy n (2 * k) with h | h | h
  · exact enough_mirror (by omega) (by omega) h.le (enough_of_exact (by omega) (by omega) (by omega) (H (n - k) (by omega) n (by omega) (by omega)))
  · exact enough_two (by omega) h
  · exact enough_of_exact (by omega) h h2 (H k (by omega) n h h2)

/-- **The conjecture for all large `k` and `4 k / 3 < n < 4 k`.** -/
theorem akMiddle (hA : ExactMinimum (1 / 3)) (hB : BitGap) : AKMiddle := by
  obtain ⟨K, H⟩ := enough_middle hA hB
  exact ⟨K + 1, fun k hk n h1 h2 => ak_of_enough (by omega) (by omega) (H k (by omega) n h1 h2)⟩

/-- **The conjecture for all large `k` and all `n`.** -/
theorem akLarge (hA : ExactMinimum (1 / 3)) (hB : BitGap) : AKLarge := by
  obtain ⟨K, H⟩ := enough_middle hA hB
  obtain ⟨L, S⟩ := star_large hA
  refine ⟨K + L + (4 * L ^ 3 + 3 * L ^ 2) + 1, fun k hk n hn => ak_of_enough (by omega) (by omega) ?_⟩
  rcases Nat.lt_or_ge n (4 * k) with h | h
  · rcases Nat.lt_or_ge (4 * k) (3 * n) with h' | h'
    · exact H k (by omega) n h' h
    · refine enough_mirror (by omega) hn (by omega) (enough_star (by omega) (by omega) fun x hx => ?_)
      rcases Nat.lt_or_ge (n - k) L with small | large
      · have a := Nat.pow_le_pow_left small.le 3
        have b := Nat.pow_le_pow_left small.le 2
        exact star_many (by omega) (by omega) x hx.ge
      · exact (S (n - k) large n (by omega)).bound x hx.ge
  · exact enough_star (by omega) hn fun x hx => (S k (by omega) n h).bound x hx.ge

/-- **The largest families without a perfect fractional matching** for `2 k < n < 3 k`. -/
theorem largestBelow (hB : BitGap) : LargestBelow := by
  obtain ⟨K, H⟩ := exactBelow hB
  refine ⟨K + 5, fun k hk n h2 h3 F hF hm hc => ?_⟩
  have E := H k (by omega) n h2 h3
  have A := ak_of_enough (by omega) (by omega) (enough_of_exact (by omega) h2 (by omega) E)
  obtain ⟨e1, e2, -, τ, hτ, e4⟩ := E
  obtain ⟨x, hx, sub⟩ := unmatched_losers (by omega) (by omega) hF hm
  -- the complement of an extremal family is at most as large as `F`
  obtain ⟨J, hJ⟩ := exists_J (n := n) (j := τ.j) ((admitted_j' hτ).trans (by omega))
  obtain ⟨y, hy, wy⟩ := occurs (by omega) h2 hτ hJ
  have up := A.2 ⟨powersetCard k univ \ wins k y, sdiff_subset, not_matched (by omega) hy fun S hS => by
    obtain ⟨a, b⟩ := mem_sdiff.1 hS
    by_contra hc
    exact b (mem_filter.2 ⟨a, not_lt.1 hc⟩), rfl⟩
  have c1 := losers_card (k := k) y
  have c2 := losers_card (k := k) x
  have c3 := card_le_card sub
  have c4 := e1 x hx.ge
  rw [wy, e4 J hJ] at c1
  rw [wy] at up
  obtain ⟨σ, hσ, I, hI, w⟩ := e2 x hx.ge (by omega)
  exact ⟨σ, hσ, I, hI, by rw [← w]; exact eq_of_subset_of_card_le sub (by omega)⟩

end AK
