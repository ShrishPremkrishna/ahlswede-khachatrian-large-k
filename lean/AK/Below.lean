import AK.Least
import AK.Stability
import AK.TwoStable

/-!
# The exact minimum below three blocks, from the inequality for bits

One shift of the numbers makes the family of nonnegative `k`-sums and the halfspace for independent trials agree up to a small error; the gap
for bits gives an admitted family near the halfspace, so near the `k`-sums; the stability theorems make it equal.
-/

namespace AK

open Finset hiding dens
open Real KSums

lemma prodP_mono {n : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {A B : Finset (Fin n) → Prop} (h : ∀ S, A S → B S) : prodP p A ≤ prodP p B := by
  classical
  rw [prodP_eq, prodP_eq]
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg h0 h1 S)
  by_cases hA : A S
  · simp [hA, h S hA]
  · simp only [hA, ite_false]; split_ifs <;> norm_num

lemma dens_congr {n k : ℕ} {A B : Finset (Fin n) → Prop} (h : ∀ S, A S ↔ B S) : dens k A = dens k B := by
  have : A = B := funext fun S => propext (h S)
  rw [this]

/-- The claim for total 0. -/
theorem zero_below (hB : BitGap) : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 3 * k → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(wins k x) ≤ least n k →
    ∃ τ ∈ admitted n k, ∃ J : Finset (Fin n), #J = τ.j ∧ wins k x = fam k τ.R J := by
  obtain ⟨η₁, e1, K₁, H1⟩ := stability (ε := 1 / 10 ^ 7) (by norm_num) (by norm_num) 5
  obtain ⟨η₂, e2, K₂, H2⟩ := near_two
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (min η₁ η₂) (1 / 20) / 2 := ⟨_, rfl⟩
  have m0 := lt_min (lt_min e1 e2) (by norm_num : (0 : ℝ) < 1 / 20)
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d1 : 2 * δ ≤ η₁ := by rw [hδ]; linarith [min_le_left (min η₁ η₂) (1 / 20), min_le_left η₁ η₂]
  have d2 : 2 * δ ≤ η₂ := by rw [hδ]; linarith [min_le_left (min η₁ η₂) (1 / 20), min_le_right η₁ η₂]
  have d3 : 2 * δ ≤ 1 / 20 := by rw [hδ]; linarith [min_le_right (min η₁ η₂) (1 / 20)]
  obtain ⟨γ, g0, G⟩ := hB δ d0
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min δ (γ / 4) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min d0 (by linarith)
  have ε1 : ε ≤ δ := by rw [hε]; exact min_le_left _ _
  have ε2 : ε ≤ γ / 4 := by rw [hε]; exact min_le_right _ _
  obtain ⟨K₃, H3⟩ := approx ε0
  obtain ⟨K₄, H4⟩ := fam_dens ε0
  obtain ⟨K₅, H5⟩ := least_le
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅ + 10, fun k hk n h2 h3 x hx hcount => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2R : (2 * k : ℝ) < n := by exact_mod_cast h2
  have h3R : (n : ℝ) < 3 * k := by exact_mod_cast h3
  have p1 : 1 / 3 < (k / n : ℝ) := by rw [lt_div_iff₀ n0]; linarith
  have p2 : (k / n : ℝ) < 1 / 2 := by rw [div_lt_iff₀ n0]; linarith
  have p0 : 0 ≤ (k / n : ℝ) := by linarith
  have p1' : (k / n : ℝ) ≤ 1 := by linarith
  have C0 : (0 : ℝ) < n.choose k := choose_cast_pos (by omega)
  obtain ⟨b, hb⟩ := H3 k (by omega) n h2.le (by omega) x hx
  set Hf := Half (k / n : ℝ) (fun i => x i - b)
  -- the total
  have t := (hb ∅ {0} (by simp)).1
  simp only [inter_empty, card_empty, mem_singleton, and_true] at t
  rw [dens_wins] at t
  obtain ⟨σ, hσ, hlow, hle⟩ := low_least (by omega : 5 ≤ k) h2 h3
  obtain ⟨I, hI⟩ := exists_J (n := n) (j := σ.j) ((admitted_j' hσ).trans (by omega))
  have f1 : (#(wins k x) : ℝ) / n.choose k ≤ low (k / n) + ε := by
    have a := (abs_le.1 (H4 k (by omega) n h2.le (by omega) σ (admitted_j' hσ) I hI)).2
    have c : (#(wins k x) : ℝ) / n.choose k ≤ #(fam k σ.R I) / n.choose k :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcount.trans (hle I hI)) C0.le
    rw [hlow]; linarith
  have near : prodP (k / n : ℝ) Hf ≤ low (k / n) + 2 * ε := by linarith [(abs_le.1 t).1]
  obtain ⟨τ, hτ, J, hJ, hbad⟩ := G (k / n) p1 p2 n (fun i => x i - b) (by change prodP (k / n : ℝ) Hf < _; linarith)
  have hτ' := hτ
  rw [admittedAt_eq h2 h3] at hτ
  have hj := admitted_j' hτ
  refine ⟨τ, hτ, J, hJ, ?_⟩
  have b1 : prodP (k / n : ℝ) (fun B => ¬Hf B ∧ #(B ∩ J) ∈ τ.R) ≤ δ := (prodP_mono p0 p1' fun B h => by tauto).trans hbad
  have b2 : prodP (k / n : ℝ) (fun B => Hf B ∧ #(B ∩ J) ∈ range 6 \ τ.R) ≤ δ := (prodP_mono p0 p1' fun B h => by
    rw [mem_sdiff] at h; tauto).trans hbad
  have s1 : dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ τ.R) ≤ 2 * δ := by linarith [(abs_le.1 (hb J τ.R (hJ ▸ hj)).2).2]
  have s2 : dens k (fun S => 0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∉ τ.R) ≤ 2 * δ := by
    have a := (abs_le.1 (hb J (range 6 \ τ.R) (hJ ▸ hj)).1).2
    rw [dens_congr (B := fun S => 0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ range 6 \ τ.R) fun S => by
      have : #(S ∩ J) < 6 := Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans (hJ ▸ hj))
      rw [mem_sdiff, mem_range]; tauto]
    linarith
  have hc : #(wins k x) ≤ #(fam k τ.R J) := hcount.trans (H5 k (by omega) n h2 h3 τ hτ J hJ)
  rcases le_total ((2 + 1 / 10 ^ 7) * (k : ℝ)) (n : ℝ) with far | close
  · refine H1 k (by omega) n far (by norm_num; linarith) τ hj ?_ J hJ x hx.ge hc (s1.trans d1)
    unfold admitted at hτ
    simp only [show ¬3 * k < n by omega, show ¬n = 3 * k by omega, ite_false] at hτ
    split_ifs at hτ <;> simp only [mem_insert, mem_singleton] at hτ
    · rcases hτ with rfl | rfl | rfl
      · exact Q_T (by omega)
      · exact Q_M (by omega) (by omega) h2.le h3.le
      · exact Q_Z (by omega) (by omega) h2.le h3.le
    · rcases hτ with rfl | rfl
      · exact Q_T (by omega)
      · exact Q_Z (by omega) (by omega) h2.le h3.le
    · rcases hτ with rfl | rfl | rfl
      · exact Q_T (by omega)
      · exact Q_P (by omega)
      · exact Q_Z (by omega) (by omega) h2.le h3.le
  · -- near `n = 2 k` only the family avoiding two points is possible
    have p3 : 0.4999 ≤ (k / n : ℝ) := by rw [le_div_iff₀ n0]; norm_num at close ⊢; linarith
    have up : τ.prob (k / n) ≤ low (k / n) + 3 * δ := by
      rw [← prodP_fam _ τ hJ, prodP_add _ Hf]
      have := prodP_mono p0 p1' (A := fun B => Hf B ∧ #(B ∩ J) ∈ τ.R) (B := Hf) fun B h => h.1
      linarith
    have lz : low (k / n : ℝ) ≤ 0.26 := by
      have : kZ ∈ admittedAt (k / n : ℝ) := by unfold admittedAt; split_ifs <;> simp
      refine (low_le_prob p1 p2 this).trans ?_
      rw [prob_Z]; nlinarith
    have hZ : τ = kZ := by
      unfold admittedAt at hτ'
      rw [ite_eq_right (by linarith : ¬(k / n : ℝ) < 2 / 5), ite_eq_right (by intro h; linarith : ¬(k / n : ℝ) = 2 / 5)] at hτ'
      simp only [mem_insert, mem_singleton] at hτ'
      set p : ℝ := k / n
      have T : 0.45 ≤ kT.prob p := by rw [prob_T]; nlinarith [mul_nonneg (sub_nonneg.2 p3) (sub_nonneg.2 p2.le), mul_nonneg (sub_nonneg.2 p2.le) (sq_nonneg p)]
      rcases hτ' with rfl | rfl | rfl
      · linarith
      · have e : kT.prob p - kP.prob p = 3 * (p * (1 - p)) ^ 2 * (1 - 2 * p) := by rw [prob_T, prob_P]; ring
        have a : (p * (1 - p)) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg p0 (by linarith)) (by nlinarith)
        have : (p * (1 - p)) ^ 2 * (1 - 2 * p) ≤ 1 * 0.0002 := mul_le_mul a (by linarith) (by linarith) zero_le_one
        linarith
      · rfl
    subst hZ
    refine H2 k (by omega) n h2 close J hJ x hx ?_ (s1.trans d2) (s2.trans d2)
    rw [card_Z (by omega) hJ] at hc; exact hc

/-- **The inequality for bits gives the exact minimum for `2 k < n < 3 k`** and all large `k`, with all cases of equality. -/
theorem exactBelow (hB : BitGap) : ExactBelow := by
  obtain ⟨K₁, H1⟩ := zero_below hB
  obtain ⟨K₂, H2⟩ := least_le
  refine ⟨K₁ + K₂ + 5, fun k hk n h2 h3 => ?_⟩
  have H1 := H1 k (by omega) n h2 h3
  have H2 := H2 k (by omega) n h2 h3
  have key : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → #(wins k x) ≤ least n k → #(wins k x) = least n k ∧
      ∃ τ ∈ admitted n k, ∃ J : Finset (Fin n), #J = τ.j ∧ wins k x = fam k τ.R J := fun x hx hc => by
    have sub : wins k (cen x) ⊆ wins k x := fun S hS => by
      unfold wins at hS ⊢
      rw [mem_filter] at hS ⊢
      exact ⟨hS.1, hS.2.trans (sum_le_sum fun i _ => cen_le hx i)⟩
    obtain ⟨τ, hτ, J, hJ, e⟩ := H1 (cen x) (sum_cen (by omega) x) ((card_le_card sub).trans hc)
    have l := H2 τ hτ J hJ
    have e2 := eq_of_subset_of_card_le sub (by rw [e]; exact hc.trans l)
    refine ⟨le_antisymm hc ?_, τ, hτ, J, hJ, e2 ▸ e⟩
    rw [← e2, e]; exact l
  refine ⟨fun x hx => ?_, fun x hx he => (key x hx he.le).2, fun τ hτ J hJ => ?_, ?_⟩
  · by_contra hlt
    exact hlt (key x hx (not_le.1 hlt).le).1.ge
  · obtain ⟨x, s, w⟩ := occurs (by omega) h2 hτ hJ
    exact ⟨x, s.ge, w⟩
  · unfold least admitted
    simp only [show ¬3 * k < n by omega, show ¬n = 3 * k by omega, ite_false]
    split_ifs
    · rcases le_total (cT n k) (cM n k) with h | h
      · exact ⟨kT, by simp, fun J hJ => by rw [min_eq_left h, card_T (by omega) hJ]⟩
      · exact ⟨kM, by simp, fun J hJ => by rw [min_eq_right h, card_M (by omega) hJ]⟩
    · exact ⟨kT, by simp, fun J hJ => card_T (by omega) hJ⟩
    · rcases le_total (cP n k) (cZ n k) with h | h
      · exact ⟨kP, by simp, fun J hJ => by rw [min_eq_left h, card_P (by omega) hJ]⟩
      · exact ⟨kZ, by simp, fun J hJ => by rw [min_eq_right h, card_Z (by omega) hJ]⟩

end AK
