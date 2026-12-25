import AK.Approx
import AK.Kinds

/-!
# The least count and the least probability

`admitted` and `least` for `k`-sets correspond to `admittedAt` and `low` for bits; for large `k` no admitted family is smaller than `least`.
-/

namespace AK

open Finset hiding dens
open Real KSums

lemma admittedAt_eq {n k : ℕ} (h2 : 2 * k < n) (h3 : n < 3 * k) : admittedAt (k / n : ℝ) = admitted n k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e1 : ((k : ℝ) / n < 2 / 5) ↔ 5 * k < 2 * n := by
    rw [div_lt_div_iff₀ n0 (by norm_num), ← Nat.cast_lt (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have e2 : ((k : ℝ) / n = 2 / 5) ↔ 2 * n = 5 * k := by
    rw [div_eq_div_iff n0.ne' (by norm_num), ← Nat.cast_inj (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  unfold admittedAt admitted
  simp only [e1, e2, show ¬3 * k < n by omega, show ¬n = 3 * k by omega, ite_false]

/-- One admitted family attains both the least probability and the least count. -/
lemma low_least {n k : ℕ} (hk : 5 ≤ k) (h2 : 2 * k < n) (h3 : n < 3 * k) : ∃ τ ∈ admitted n k, low (k / n : ℝ) = τ.prob (k / n) ∧
    ∀ J : Finset (Fin n), #J = τ.j → least n k ≤ #(fam k τ.R J) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e1 : ((k : ℝ) / n < 2 / 5) ↔ 5 * k < 2 * n := by
    rw [div_lt_div_iff₀ n0 (by norm_num), ← Nat.cast_lt (α := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have e2 : ((k : ℝ) / n = 2 / 5) ↔ 2 * n = 5 * k := by
    rw [div_eq_div_iff n0.ne' (by norm_num), ← Nat.cast_inj (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  unfold admitted low least
  simp only [e1, e2, show ¬3 * k < n by omega, show ¬n = 3 * k by omega, ite_false]
  split_ifs
  · rcases le_total (kT.prob (k / n)) (kM.prob (k / n)) with h | h
    · exact ⟨kT, by simp, min_eq_left h, fun J hJ => (min_le_left _ _).trans (card_T (by omega) hJ).ge⟩
    · exact ⟨kM, by simp, min_eq_right h, fun J hJ => (min_le_right _ _).trans (card_M hk hJ).ge⟩
  · exact ⟨kT, by simp, rfl, fun J hJ => (card_T (by omega) hJ).ge⟩
  · rcases le_total (kP.prob (k / n)) (kZ.prob (k / n)) with h | h
    · exact ⟨kP, by simp, min_eq_left h, fun J hJ => (min_le_left _ _).trans (card_P hk hJ).ge⟩
    · exact ⟨kZ, by simp, min_eq_right h, fun J hJ => (min_le_right _ _).trans (card_Z (by omega) hJ).ge⟩

lemma exists_J {n j : ℕ} (h : j ≤ n) : ∃ J : Finset (Fin n), #J = j := by
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := j) (by simpa using h)
  exact ⟨J, hJ⟩

/-- The families that are not candidates for the minimum are larger by a fixed part. -/
lemma third {p : ℝ} (h1 : 1 / 3 ≤ p) (h2 : p ≤ 1 / 2) : (p ≤ 2 / 5 → kT.prob p + 1 / 200 ≤ kZ.prob p) ∧
    (2 / 5 ≤ p → p ≤ 21 / 50 → kP.prob p + 1 / 200 ≤ kT.prob p) ∧ (21 / 50 ≤ p → kZ.prob p + 1 / 200 ≤ kT.prob p) := by
  rw [prob_T, prob_Z, prob_P]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg p), mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]
  · have e : 3 * p ^ 2 * (1 - p) + p ^ 3 - (10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5) = 3 * (p * (1 - p)) ^ 2 * (1 - 2 * p) := by ring
    have a : 0.24 ≤ p * (1 - p) := by nlinarith
    have b : 0.24 ^ 2 ≤ (p * (1 - p)) ^ 2 := pow_le_pow_left₀ (by norm_num) a 2
    have c : (0.16 : ℝ) ≤ 1 - 2 * p := by linarith
    have := mul_le_mul b c (by norm_num) (by positivity)
    norm_num at this ⊢; linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg p)]

lemma admitted_j' {n k : ℕ} {τ : Kind} (h : τ ∈ admitted n k) : τ.j ≤ 5 := by
  unfold admitted at h
  split_ifs at h <;> simp only [mem_insert, mem_singleton] at h <;> [rcases h with rfl | rfl; subst h; rcases h with rfl | rfl | rfl; rcases h with rfl | rfl; rcases h with rfl | rfl | rfl] <;> decide

/-- No admitted family is smaller than `least`. -/
theorem least_le : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 3 * k → ∀ τ ∈ admitted n k, ∀ J : Finset (Fin n), #J = τ.j → least n k ≤ #(fam k τ.R J) := by
  obtain ⟨K, H⟩ := fam_dens (ε := 1 / 500) (by norm_num)
  refine ⟨max K 5, fun k hk n h2 h3 τ hτ J hJ => ?_⟩
  have k5 : 5 ≤ k := le_trans (le_max_right _ _) hk
  have H := H k (le_trans (le_max_left _ _) hk) n h2.le (by omega)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2R : (2 * k : ℝ) < n := by exact_mod_cast h2
  have h3R : (n : ℝ) < 3 * k := by exact_mod_cast h3
  have p1 : 1 / 3 ≤ (k / n : ℝ) := by rw [le_div_iff₀ n0]; linarith
  have p2 : (k / n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ n0]; linarith
  have C0 : (0 : ℝ) < n.choose k := choose_cast_pos (by omega)
  obtain ⟨t1, t2, t3⟩ := third p1 p2
  -- comparison of two families by their probabilities
  have cmp : ∀ (σ τ : Kind), σ.j ≤ 5 → τ.j ≤ 5 → σ.prob (k / n) + 1 / 200 ≤ τ.prob (k / n) → ∀ I J : Finset (Fin n), #I = σ.j → #J = τ.j → #(fam k σ.R I) ≤ #(fam k τ.R J) :=
    fun σ τ hσ hτ h I J hI hJ => by
      have a := (abs_le.1 (H σ hσ I hI)).2
      have b := (abs_le.1 (H τ hτ J hJ)).1
      have : (#(fam k σ.R I) : ℝ) / n.choose k ≤ #(fam k τ.R J) / n.choose k := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right C0).1 this
  obtain ⟨I2, hI2⟩ := exists_J (n := n) (j := 2) (by omega)
  obtain ⟨I3, hI3⟩ := exists_J (n := n) (j := 3) (by omega)
  obtain ⟨I5, hI5⟩ := exists_J (n := n) (j := 5) (by omega)
  unfold admitted at hτ
  unfold least
  simp only [show ¬3 * k < n by omega, show ¬n = 3 * k by omega, ite_false] at hτ ⊢
  split_ifs at hτ ⊢ with c1 c2 <;> simp only [mem_insert, mem_singleton] at hτ
  · rcases hτ with rfl | rfl | rfl
    · exact (min_le_left _ _).trans (card_T (by omega) hJ).ge
    · exact (min_le_right _ _).trans (card_M k5 hJ).ge
    · have p3 : (k / n : ℝ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ n0 (by norm_num)]; have : (5 * k : ℝ) < 2 * n := by exact_mod_cast c1
        linarith
      refine (min_le_left _ _).trans ?_
      rw [← card_T (n := n) (by omega) hI3]
      exact cmp kT kZ (by decide) (by decide) (t1 p3) I3 J hI3 hJ
  · rcases hτ with rfl | rfl
    · exact (card_T (by omega) hJ).ge
    · have p3 : (k / n : ℝ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ n0 (by norm_num)]; have : (2 * n : ℝ) = 5 * k := by exact_mod_cast c2
        linarith
      rw [← card_T (n := n) (by omega) hI3]
      exact cmp kT kZ (by decide) (by decide) (t1 p3) I3 J hI3 hJ
  · rcases hτ with rfl | rfl | rfl
    · have p3 : 2 / 5 ≤ (k / n : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) n0]; have : (2 * n : ℝ) ≤ 5 * k := by exact_mod_cast (by omega : 2 * n ≤ 5 * k)
        linarith
      rcases le_total (k / n : ℝ) (21 / 50) with h | h
      · refine (min_le_left _ _).trans ?_
        rw [← card_P (n := n) k5 hI5]
        exact cmp kP kT (by decide) (by decide) (t2 p3 h) I5 J hI5 hJ
      · refine (min_le_right _ _).trans ?_
        rw [← card_Z (n := n) (by omega) hI2]
        exact cmp kZ kT (by decide) (by decide) (t3 h) I2 J hI2 hJ
    · exact (min_le_left _ _).trans (card_P k5 hJ).ge
    · exact (min_le_right _ _).trans (card_Z (by omega) hJ).ge

end AK
