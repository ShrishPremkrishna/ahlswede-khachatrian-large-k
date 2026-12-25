import AK.ZoneSum
import AK.Zone

/-!
# Probabilities of the patterns in a zone leaf

The integer sums bound the probability of the winning patterns from above and that of the gain patterns from below, up to the factor `S ^ j`.
-/

namespace AK

open Finset Real KSums

variable {p S : ℝ} {p₁ p₂ : ℕ}

lemma pw_scale {j : ℕ} (A : Finset (Fin j)) : pw p A * S ^ j = (p * S) ^ #A * ((1 - p) * S) ^ (j - #A) := by
  have c : #A ≤ j := by simpa using card_le_univ A
  have e : S ^ j = S ^ #A * S ^ (j - #A) := by rw [← pow_add, Nat.add_sub_cancel' c]
  rw [pw, e, mul_pow, mul_pow]; ring

lemma win_le (hb : Bias p₁ p₂ p S) (hp : 0 ≤ p) (hp1 : p ≤ 1) {τ : Kind} {R : ℕ → Bool} (hR : ∀ c ≤ τ.j, R c = true ↔ c ∈ τ.R) :
    τ.prob p * S ^ τ.j ≤ ((∑ A : Finset (Fin τ.j), bif R #A then p₂ ^ #A * (SS - p₁) ^ (τ.j - #A) else 0 : ℕ) : ℝ) := by
  have p12 : p₁ ≤ p₂ := Nat.cast_le (α := ℝ).1 (hb.lo.trans hb.hi)
  have c1 : ((SS - p₁ : ℕ) : ℝ) = S - p₁ := by rw [Nat.cast_sub (p12.trans hb.one), ← hb.eS]
  have q0 : 0 ≤ (1 - p) * S := mul_nonneg (by linarith) hb.S0.le
  rw [prob_eq, sum_mul, sum_filter, Nat.cast_sum]
  refine sum_le_sum fun A _ => ?_
  have c : #A ≤ τ.j := by simpa using card_le_univ A
  by_cases h : #A ∈ τ.R
  · rw [ite_eq_left h, (hR _ c).2 h, Bool.cond_true, pw_scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, c1]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hp hb.S0.le) hb.hi _) (pow_le_pow_left₀ q0 (by linarith [hb.lo]) _) (pow_nonneg q0 _) (by positivity)
  · rw [ite_eq_right h]; exact Nat.cast_nonneg _

lemma gain_le (hb : Bias p₁ p₂ p S) (hp : 0 ≤ p) {j : ℕ} (K : Finset (Fin j) → Bool) :
    ((∑ A : Finset (Fin j), bif K A then p₁ ^ #A * (SS - p₂) ^ (j - #A) else 0 : ℕ) : ℝ) ≤ patP p (univ.filter fun A => K A = true) * S ^ j := by
  have c2 : ((SS - p₂ : ℕ) : ℝ) = S - p₂ := by rw [Nat.cast_sub hb.one, ← hb.eS]
  have q0 : (0 : ℝ) ≤ S - p₂ := by rw [← c2]; exact Nat.cast_nonneg _
  rw [patP, sum_mul, sum_filter, Nat.cast_sum]
  refine sum_le_sum fun A _ => ?_
  by_cases h : K A = true
  · have e := pw_scale (p := p) (S := S) A
    rw [pw] at e
    rw [ite_eq_left h, h, Bool.cond_true, e, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, c2]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hb.lo _) (pow_le_pow_left₀ q0 (by linarith [hb.hi]) _) (pow_nonneg q0 _) (pow_nonneg (mul_nonneg hp hb.S0.le) _)
  · rw [ite_eq_right h, Bool.eq_false_iff.2 h, Bool.cond_false, Nat.cast_zero]

end AK
