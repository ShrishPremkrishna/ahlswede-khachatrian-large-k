import KSums.Part3
import KSums.Part10
import AK.Interface

/-!
# The zone lemma

A list whose `τ.j` large weights decide the event up to a small error has probability at least `τ.prob p` (`InZone.le`), and if its
probability is close to `τ.prob p` then the error is small (`InZone.gap`).

`u` is the probability that the other weights `r` turn a winning pattern into a loss, `V` a lower bound for the probability that they turn
a gain pattern into a win. The total is at least `w (1 - u) + w' V`; two disjoint copies of `r` give a lower bound of `V` against `u`.
-/

namespace AK

open Finset Real KSums

/-! ### The head and the rest -/

lemma ex_append (p : ℝ) (f : ℝ → ℝ) (l r : List ℝ) (z : ℝ) : ex p f (l ++ r) z = ex p (fun y => ex p f r y) l z := by
  induction l generalizing z with
  | nil => rfl
  | cons w l ih => simp only [List.cons_append, ex, ih]

/-- The weight of a pattern. -/
noncomputable def pw (p : ℝ) {j : ℕ} (A : Finset (Fin j)) : ℝ := p ^ #A * (1 - p) ^ (j - #A)

lemma pr_head (p : ℝ) {j : ℕ} (a : Fin j → ℝ) (r : List ℝ) : pr p (List.ofFn a ++ r) 0 = ∑ A, pw p A * pr p r (off p a A) := by
  rw [pr, ex_append, ← mean_ex]
  exact sum_congr rfl fun A _ => by rw [zero_add]; rfl

lemma pw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {j : ℕ} (A : Finset (Fin j)) : 0 ≤ pw p A :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)

lemma pw_sum (p : ℝ) (j : ℕ) : ∑ A : Finset (Fin j), pw p A = 1 := by
  have := sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset (Fin j))
  rw [powerset_univ, card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at this
  exact this

/-- The probability of the winning patterns. -/
lemma prob_eq (τ : Kind) (p : ℝ) : τ.prob p = ∑ A : Finset (Fin τ.j) with #A ∈ τ.R, pw p A := by
  have h := sum_powerset_apply_card (x := (univ : Finset (Fin τ.j))) (fun m => if m ∈ τ.R then p ^ m * (1 - p) ^ (τ.j - m) else 0)
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [sum_filter]
  refine Eq.trans ?_ h.symm
  simp only [nsmul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter, Kind.prob]
  refine Eq.trans ?_ (sum_subset (fun m hm => (mem_filter.1 hm).2) fun m hm hm' => ?_ : _ = ∑ m ∈ τ.R, (τ.j.choose m : ℝ) * (p ^ m * (1 - p) ^ (τ.j - m))).symm
  · exact sum_congr rfl fun m _ => by ring
  have : τ.j < m := by
    by_contra hc; exact hm' (mem_filter.2 ⟨mem_range.2 (by omega), hm⟩)
  rw [Nat.choose_eq_zero_of_lt this]; simp

variable {p κ : ℝ} {τ : Kind}

/-- The facts about the rest `r` on which both forms of the zone lemma rest. -/
lemma zone_facts (h1 : 1 / 3 < p) (h2 : p < 1 / 2) {H θ lam s ρ : ℝ} {r : List ℝ} (H0 : 0 < H) (hr : sq2 r ≤ s * H ^ 2)
    (ok : ZoneOK p κ θ lam s ρ) : ∃ u V : ℝ, u = 1 - pr p r (θ * H) ∧ V = pr p r (-(lam * H)) ∧ 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ V ∧ V ≤ 1 ∧
      u ≤ p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2) ∧
      (0 < u → cC p * (ρ * (p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2))) + cD p * √ρ + κ ≤ cC p * V + cD p * √(V / u)) := by
  obtain ⟨θ0, s0, hlam, hm, hZ⟩ := ok
  have h0 : 0 < p := by linarith
  have q0 : 0 < 1 - p := by linarith
  obtain ⟨hb, b0, b1⟩ := bb_facts h0.le h2.le
  have θH : 0 < θ * H := mul_pos θ0 H0
  have u0 := sub_nonneg.2 (pr_le_one h0.le (by linarith : p ≤ 1) r (θ * H))
  have u1 : 1 - pr p r (θ * H) ≤ 1 := by linarith [pr_nonneg h0.le (by linarith : p ≤ 1) r (θ * H)]
  have V0 := pr_nonneg h0.le (by linarith : p ≤ 1) r (-(lam * H))
  have V1 := pr_le_one h0.le (by linarith : p ≤ 1) r (-(lam * H))
  refine ⟨_, _, rfl, rfl, u0, u1, V0, V1, ?_, fun up => hZ.trans ?_⟩
  · have c := cantelli_pr h0.le (by linarith) θH r
    have d : θ ^ 2 / (p * (1 - p) * s + θ ^ 2) ≤ (θ * H) ^ 2 / ((θ * H) ^ 2 + p * (1 - p) * sq2 r) := by
      have := sq2_nonneg r
      have k : p * (1 - p) * sq2 r ≤ p * (1 - p) * (s * H ^ 2) := by gcongr
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg θ)]
    have e : p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2) = 1 - θ ^ 2 / (p * (1 - p) * s + θ ^ 2) := by field_simp; ring
    rw [e]; linarith
  · have hU : ex p (ind (Set.Iio (-(θ * H)))) r 0 = 1 - pr p r (θ * H) := by rw [ex_Iio, zero_sub, neg_neg]
    have hV : ex p (ind (Set.Ici (lam * H))) r 0 = pr p r (-(lam * H)) := by rw [pr_eq_ind, zero_sub]
    have D0 : 0 ≤ cD p := div_nonneg (mul_nonneg b0 (by linarith)) (by norm_num)
    refine (tails part1 h0 h2.le r (by nlinarith) hU hV up fun x hx acc hacc => ?_).trans ?_
    · have z0 : 0 < (bb p * θ - lam) * H := mul_pos hm H0
      have hz : (bb p * θ - lam) * H ≤ -(bb p * x) - lam * H := by nlinarith [mul_le_mul_of_nonneg_left hx.le b0]
      refine le_trans ?_ (pr_mono b0 b1 acc hz)
      refine le_trans ?_ (cantelli_pr b0 b1 z0 acc)
      have v0 : 0 ≤ bb p * (1 - bb p) := mul_nonneg b0 (by linarith)
      have a0 := sq2_nonneg acc
      have k : bb p * (1 - bb p) * sq2 acc ≤ bb p * (1 - bb p) * (s * H ^ 2) := by gcongr; exact hacc.trans hr
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg (bb p * θ - lam))]
    · refine add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ u0)) D0) _
      nlinarith [mul_nonneg u0 V0, mul_nonneg V0 V0, mul_nonneg u0 (mul_nonneg V0 (sub_nonneg.2 V1))]

/-- The total against `u` and `V`. -/
lemma zone_total (h0 : 0 ≤ p) (h1 : p ≤ 1) {a : Fin τ.j → ℝ} {r : List ℝ} {G : Finset (Finset (Fin τ.j))} (hG : ∀ A ∈ G, #A ∉ τ.R) {z y : ℝ}
    (hz : ∀ A, #A ∈ τ.R → z ≤ off p a A) (hy : ∀ A ∈ G, y ≤ off p a A) :
    τ.prob p * pr p r z + patP p G * pr p r y ≤ pr p (List.ofFn a ++ r) 0 := by
  rw [pr_head, prob_eq, patP, sum_mul, sum_mul, ← sum_filter_add_sum_filter_not univ (fun A : Finset (Fin τ.j) => #A ∈ τ.R)]
  refine add_le_add (sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (pr_mono h0 h1 r (hz A (mem_filter.1 hA).2)) (pw_nonneg h0 h1 A)) ?_
  refine (sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (pr_mono h0 h1 r (hy A hA)) (pw_nonneg h0 h1 A)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun A hA => mem_filter.2 ⟨mem_univ A, hG A hA⟩) fun A _ _ => mul_nonneg (pw_nonneg h0 h1 A) (pr_nonneg h0 h1 r _)

lemma patP_pos (h0 : 0 < p) (h1 : p < 1) {j : ℕ} {G : Finset (Finset (Fin j))} (hG : G.Nonempty) : 0 < patP p G :=
  sum_pos (fun A _ => mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)) hG

lemma prob_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ τ.prob p := by
  rw [prob_eq]; exact sum_nonneg fun A _ => pw_nonneg h0 h1 A

lemma prob_le_one (h0 : 0 ≤ p) (h1 : p ≤ 1) : τ.prob p ≤ 1 := by
  rw [prob_eq, ← pw_sum p τ.j]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ => pw_nonneg h0 h1 A

/-- **The zone lemma**: a list in the zone of `τ` has probability at least `τ.prob p`. -/
theorem InZone.le {l : List ℝ} (h1 : 1 / 3 < p) (h2 : p < 1 / 2) (hκ : 0 ≤ κ) (h : InZone p κ τ l) : τ.prob p ≤ pr p l 0 := by
  obtain ⟨a, r, H, θ, lam, s, G, hp, H0, hr, hG, hGR, hθ, hl, ok⟩ := h
  have h0 : 0 < p := by linarith
  have w0 : 0 ≤ τ.prob p := prob_nonneg h0.le (by linarith)
  have g0 := patP_pos h0 (by linarith : p < 1) hG
  have ρ0 : 0 ≤ τ.prob p / patP p G := div_nonneg w0 g0.le
  obtain ⟨u, V, eu, eV, u0, u1, V0, V1, hu, hZ⟩ := zone_facts h1 h2 H0 hr ok
  have t := zone_total h0.le (by linarith) hGR hθ hl (r := r)
  rw [← pr_perm p hp, ← eV, show pr p r (θ * H) = 1 - u by rw [eu]; ring] at t
  by_contra hc
  push Not at hc
  set ρ := τ.prob p / patP p G
  have e : τ.prob p = ρ * patP p G := by simp only [ρ]; field_simp
  have hV : V < ρ * u := by
    refine lt_of_mul_lt_mul_left ?_ g0.le
    rw [show patP p G * (ρ * u) = τ.prob p * u by rw [e]; ring]; linarith
  have up : 0 < u := by
    rcases u0.eq_or_lt with z | z
    · rw [← z, mul_zero] at hV; linarith
    · exact z
  have b := bb_facts h0.le h2.le
  have C0 : 0 < cC p := by have := mul_nonneg b.2.1 (sub_nonneg.2 b.2.2); unfold cC; linarith
  have D0 : 0 ≤ cD p := div_nonneg (mul_nonneg b.2.1 (by linarith [b.2.1])) (by norm_num)
  have k1 : √(V / u) ≤ √ρ := sqrt_le_sqrt (by rw [div_le_iff₀ up]; exact hV.le)
  have k2 := mul_le_mul_of_nonneg_left hu ρ0
  have k3 := mul_lt_mul_of_pos_left (hV.trans_le k2) C0
  have k4 := mul_le_mul_of_nonneg_left k1 D0
  linarith [hZ up]

end AK
