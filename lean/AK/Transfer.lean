import AK.Ball
import KSums.Part12
import AK.Statement

/-!
# Uniform `k`-sets against independent trials, with five given indices

The theorem of Part 12 with 5 in place of 3, and for `n` up to `5 k` (the proof is the same), and its consequence that a family of a kind `τ` has a fraction
of the `k`-sets that tends to `τ.prob (k / n)`, uniformly in `n` (`fam_dens`).
-/

namespace AK

open Finset Real KSums

/-- Part 12 for patterns on at most five given indices. -/
theorem transfer5 : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k ≤ n → n ≤ 5 * k → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → ∃ b : ℝ,
    ∀ D e : Finset (Fin n), #D ≤ 5 → e ⊆ D →
      |KSums.dens k (fun S => 0 ≤ ∑ i ∈ S, x i ∧ S ∩ D = e) - prodP (k / n : ℝ) (fun B => Half (k / n) (fun i => x i - b) B ∧ B ∩ D = e)| ≤ ε ∧
      |KSums.dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ S ∩ D = e) - prodP (k / n : ℝ) (fun B => ¬Half (k / n) (fun i => x i - b) B ∧ B ∩ D = e)| ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, small⟩ := part11_low (ε / 2) (by positivity)
  set h := ⌈M⌉₊
  have hh : M ≤ h := Nat.le_ceil M
  refine ⟨h + 4 + ⌈(2 * (h + 5) / ε) ^ 2⌉₊ + ⌈(2 * M / ε) ^ 2⌉₊, fun k hk n hn1 hn2 x hx => ?_⟩
  have k1 : (2 * (h + 5) / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * (h + 5) / ε) ^ 2⌉₊ ≤ n))
  have k2 : (2 * M / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(2 * M / ε) ^ 2⌉₊ ≤ n))
  have r1 : 2 * (h + 5) ≤ ε * √n := (div_le_iff₀' hε).1 (le_sqrt_of_sq_le k1)
  have r2 : 2 * M ≤ ε * √n := (div_le_iff₀' hε).1 (le_sqrt_of_sq_le k2)
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s0 := sqrt_pos.2 n0
  obtain ⟨b, H, hH, hb0, hbH⟩ := exists_shift x (h := h) (by omega)
  refine ⟨b, fun D e hD _ => ?_⟩
  set p : ℝ := k / n
  have p1 : 1 / 5 ≤ p := by rw [div_le_div_iff₀ (by norm_num) n0]; exact_mod_cast (by omega : 1 * n ≤ k * 5)
  have p2 : p ≤ 1 / 2 := by rw [div_le_div_iff₀ n0 (by norm_num)]; exact_mod_cast (by omega : k * 2 ≤ 1 * n)
  let ζ : Fin n → ℝ := fun i => if i ∈ H then 0 else x i - b
  have split : ∀ f : Fin n → ℝ, ∑ i, (if i ∈ H then 0 else f i) = ∑ i ∈ Hᶜ, f i := fun f => by
    rw [← sum_compl_add_sum H, sum_eq_zero (s := H) fun i hi => by simp [hi], add_zero]
    exact sum_congr rfl fun i hi => by simp [mem_compl.1 hi]
  have hζ : ∑ i, ζ i = 0 := (split _).trans hb0
  obtain ⟨V, hV⟩ : ∃ V, ∑ i, ζ i ^ 2 = V := ⟨_, rfl⟩
  have V0 : 0 ≤ V := hV ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hE : (#(H ∪ D) : ℝ) ≤ h + 5 := by exact_mod_cast (card_union_le H D).trans (by omega)
  -- the common bound, from the agreement of the events and the bound for the exceptional sets
  suffices main : ∃ (t : ℝ) (G : Finset (Fin n) → ℝ), 0 ≤ t ∧ (∀ B, 0 ≤ G B) ∧ t * V ≤ ε * √n / 2 ∧ ∑ B, wt p B * G B ≤ ε / 2 ∧
      ∀ S B, #S = k → (S ⊆ B ∨ B ⊆ S) → Disjoint (H ∪ D) (symmDiff S B) → t * (∑ i ∈ symmDiff S B, ζ i) ^ 2 < 1 → G B < 1 →
        (0 ≤ ∑ i ∈ S, x i ↔ Half p (fun i => x i - b) B) ∧ S ∩ D = B ∩ D by
    obtain ⟨t, G, ht, hG, htV, hGs, hpt⟩ := main
    have dv := dev_le (n := n) (k := k) (by omega) (by omega)
    have bd : (#(H ∪ D) / n + t * V / n) * ∑ B : Finset (Fin n), wt p B * |(#B : ℝ) - k| + ∑ B, wt p B * G B ≤ ε := by
      have h1 : (#(H ∪ D) / n + t * V / n : ℝ) ≤ ε * √n / n := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) n0.le
      have h2 := mul_le_mul h1 dv (sum_nonneg fun B _ => mul_nonneg (wt_nonneg (by linarith) (by linarith) B) (abs_nonneg _)) (by positivity)
      have h3 : ε * √n / n * (√n / 2) = ε / 2 := by
        rw [div_mul_div_comm, mul_assoc, mul_self_sqrt n0.le]; field_simp
      linarith
    constructor
    · refine (couple (by omega) (by omega) (by linarith) (by linarith) ht hζ hV hG fun S B a1 a2 a3 a4 a5 => ?_).trans bd
      obtain ⟨g1, g2⟩ := hpt S B a1 a2 a3 a4 a5
      rw [g1, g2]
    · refine (couple (by omega) (by omega) (by linarith) (by linarith) ht hζ hV hG fun S B a1 a2 a3 a4 a5 => ?_).trans bd
      obtain ⟨g1, g2⟩ := hpt S B a1 a2 a3 a4 a5
      rw [g1, g2]
  rcases V0.eq_or_lt with hV0 | hV0
  · refine ⟨0, fun _ => 0, le_rfl, fun _ => le_rfl, by rw [zero_mul]; exact div_nonneg (mul_nonneg hε.le s0.le) (by norm_num), by simp; linarith, fun S B a1 a2 a3 _ _ => ?_⟩
    refine agree (by omega) hx a1 a2 a3 (.inr (sum_eq_zero fun i _ => ?_))
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (ζ i)).1 (hV.trans hV0.symm) i (mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  · set t := ε * √n / (2 * V)
    have t0 : 0 < t := by positivity
    set lam := √(1 / t)
    have l0 : 0 < lam := sqrt_pos.2 (by positivity)
    have l2 : lam ^ 2 = 1 / t := sq_sqrt (by positivity)
    have hs := small p lam 0 (List.ofFn fun i => x i - b) p1 p2 l0 (by
      have MV : M * lam ^ 2 ≤ V := by
        rw [l2, mul_one_div, div_le_iff₀ t0]
        have : V * t = ε * √n / 2 := by simp only [t]; field_simp
        rw [this]; linarith
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp]
      by_cases hc : ∀ i ∉ H, (x i - b) ^ 2 ≤ lam ^ 2
      · refine MV.trans ?_
        rw [← hV]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ H
        · simp only [ζ, hi, ite_true]; rw [zero_pow two_ne_zero]; positivity
        · simp only [ζ, hi, ite_false, min_eq_left (hc i hi), le_refl]
      · push Not at hc
        obtain ⟨i, hi, hi'⟩ := hc
        calc M * lam ^ 2 ≤ #H * lam ^ 2 := by rw [hH]; gcongr
          _ = ∑ j ∈ H, min ((x j - b) ^ 2) (lam ^ 2) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun j hj => (min_eq_right (hi'.le.trans (hbH i hi j hj))).symm
          _ ≤ _ := sum_le_univ_sum_of_nonneg fun j => by positivity)
    refine ⟨t, fun B => ind (Set.Icc (-lam) lam) (0 + (∑ i ∈ B, (x i - b) - p * ∑ i, (x i - b))), t0.le, fun B => ?_, ?_, ?_, ?_⟩
    · show 0 ≤ ind _ _
      unfold ind; split_ifs <;> norm_num
    · refine le_of_eq ?_; simp only [t]; field_simp
    · rw [← mean_ex] at hs; exact hs
    · intro S B a1 a2 a3 a4 a5
      refine agree (by omega) hx a1 a2 a3 (.inl ?_)
      have b1 : |∑ i ∈ symmDiff S B, ζ i| < lam := by
        refine abs_lt_of_sq_lt_sq ?_ l0.le
        rw [l2, lt_div_iff₀ t0]; linarith
      have b2 : lam < |∑ i ∈ B, (x i - b) - p * ∑ i, (x i - b)| := by
        by_contra hc
        have : (0 + (∑ i ∈ B, (x i - b) - p * ∑ i, (x i - b))) ∈ Set.Icc (-lam) lam := by rw [zero_add]; exact abs_le.1 (not_lt.1 hc)
        simp only [ind, this, ite_true] at a5; exact lt_irrefl _ a5
      exact b1.trans b2


end AK
