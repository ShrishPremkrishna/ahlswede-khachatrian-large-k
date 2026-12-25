import KSums.Part11

/-!
# Small balls, for biases from `1/5` on

Part 11 of the published proof with `1/5` in place of `1/4`, for `n` up to `5 k`; the proof is the same.
-/

namespace KSums

open Finset Real intervalIntegral

lemma ball_low {p : ℝ} (h0 : 1 / 5 ≤ p) (h1 : p ≤ 1 / 2) (l : List ℝ) (z : ℝ) (hS : 0 < (l.map fun w => min (w ^ 2) 1).sum) :
    ex p (ind (Set.Icc (-1) 1)) l z ≤ 90 / √(l.map fun w => min (w ^ 2) 1).sum := by
  set S := (l.map fun w => min (w ^ 2) 1).sum with hSd
  have hv : 4 / 25 ≤ p * (1 - p) := by nlinarith
  set v := p * (1 - p)
  have hA : 0 < v * S := by positivity
  let s : Fin l.length → ℝ := fun i => min (l[i.1] ^ 2) 1
  have s0 : ∀ i, 0 ≤ s i := fun i => by positivity
  have hs : ∑ i, s i = S := Fin.sum_univ_fun_getElem l fun w => min (w ^ 2) 1
  have jensen : ∀ t : ℝ, exp (-(v * (l.map fun w => 1 - cos (t * w)).sum)) ≤
      ∑ i, s i / S * exp (-(v * S * (1 - cos (t * l[i.1])) / s i)) := fun t => by
    have := convexOn_exp.map_sum_le (t := univ) (w := fun i => s i / S) (p := fun i => -(v * S * (1 - cos (t * l[i.1])) / s i))
      (fun i _ => div_nonneg (s0 i) hS.le) (by rw [← sum_div, hs, div_self hS.ne']) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    rw [← Fin.sum_univ_fun_getElem l fun w => 1 - cos (t * w), mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (l[i.1]) 0 with h | h
    · simp [s, h]
    · have : 0 < s i := lt_min (by positivity) one_pos
      field_simp
  calc ex p (ind (Set.Icc (-1) 1)) l z ≤ ex p (fun y => 4 * ker y) l z := by
        refine ex_mono (by linarith) (by linarith) (fun y => ?_) l z
        unfold ind; split_ifs with h
        · linarith [ker_ge (abs_le.2 h)]
        · linarith [ker_nonneg y]
    _ = 4 * ∫ t in (0 : ℝ)..1, (1 - t) * ex p (fun y => cos (t * y)) l z := by
        rw [ex_mul]; unfold ker; rw [ex_int p (fun y => by fun_prop)]; simp only [ex_mul]
    _ ≤ 4 * ∫ t in (0 : ℝ)..1, ∑ i, s i / S * exp (-(v * S * (1 - cos (t * l[i.1])) / s i)) := by
        have c1 := ex_cont p (F := fun t y => cos (t * y)) (fun y => by fun_prop) l z
        refine mul_le_mul_of_nonneg_left (integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_) (by norm_num)
        have h := (ex_cos_le p t l z).trans (jensen t)
        have pos : 0 ≤ ∑ i, s i / S * exp (-(v * S * (1 - cos (t * l[i.1])) / s i)) := (exp_pos _).le.trans (jensen t)
        nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 ht.2), mul_nonneg ht.1 pos]
    _ = 4 * ∑ i, (s i * ∫ t in (0 : ℝ)..1, exp (-(v * S * (1 - cos (t * l[i.1])) / s i))) / S := by
        rw [integral_finsetSum fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
        congr 1; refine sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]; ring
    _ ≤ 4 * ∑ i, (s i * (9 / √(v * S))) / S := by
        gcongr 4 * ∑ i, ?_ / S with i _; exact int_weight hA _
    _ = 36 / √(v * S) := by rw [← sum_div, ← sum_mul, hs]; field_simp; norm_num
    _ ≤ 90 / √S := by
        have h3 : 2 / 5 * √S ≤ √(v * S) := by
          refine le_sqrt_of_sq_le ?_
          rw [mul_pow, sq_sqrt hS.le]; nlinarith
        rw [div_le_div_iff₀ (sqrt_pos.2 hA) (sqrt_pos.2 hS)]; linarith

/-- Part 11 for biases from `1/5` on. -/
theorem part11_low : ∀ ε > 0, ∃ M > 0, ∀ (p lam z : ℝ) (l : List ℝ), 1 / 5 ≤ p → p ≤ 1 / 2 → 0 < lam →
    M * lam ^ 2 ≤ (l.map fun w => min (w ^ 2) (lam ^ 2)).sum → ex p (ind (Set.Icc (-lam) lam)) l z ≤ ε := by
  intro ε hε
  refine ⟨(90 / ε) ^ 2, by positivity, fun p lam z l h0 h1 hl hM => ?_⟩
  have e1 : ex p (ind (Set.Icc (-lam) lam)) l z = ex p (ind (Set.Icc (-1) 1)) (l.map (lam⁻¹ * ·)) (lam⁻¹ * z) := by
    rw [ex_smul]
    refine congrArg (fun f => ex p f l z) (funext fun y => ?_)
    have : y ∈ Set.Icc (-lam) lam ↔ lam⁻¹ * y ∈ Set.Icc (-1) 1 := by
      rw [Set.mem_Icc, Set.mem_Icc, inv_mul_le_iff₀ hl, le_inv_mul_iff₀ hl]; simp
    unfold ind; split_ifs <;> tauto
  have e2 : ((l.map (lam⁻¹ * ·)).map fun w => min (w ^ 2) 1).sum = (lam ^ 2)⁻¹ * (l.map fun w => min (w ^ 2) (lam ^ 2)).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
    simp only [Function.comp]
    rw [mul_min_of_nonneg _ _ (by positivity), inv_mul_cancel₀ (by positivity), mul_pow, inv_pow]
  have h : (90 / ε) ^ 2 ≤ ((l.map (lam⁻¹ * ·)).map fun w => min (w ^ 2) 1).sum := by
    rw [e2, le_inv_mul_iff₀ (by positivity)]; linarith
  have hp : 0 < (90 / ε) ^ 2 := by positivity
  rw [e1]
  refine (ball_low h0 h1 _ _ (hp.trans_le h)).trans ?_
  rw [div_le_iff₀ (sqrt_pos.2 (hp.trans_le h)), ← div_le_iff₀' hε]
  exact le_sqrt_of_sq_le h

end KSums
