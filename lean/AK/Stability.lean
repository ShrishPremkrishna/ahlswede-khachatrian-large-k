import AK.Stable
import AK.Dens

/-!
# The stability theorem

See `AK/Stable.lean` for the idea and the tools.
-/

namespace AK

open Finset hiding dens
open KSums

set_option maxHeartbeats 1000000 in
/-- **Stability.** For `n / k` between `2 + ε` and `1 / ε`, and all kinds with at most `j₀` points in `J` that satisfy `Q`: if a population of
nonnegative total has at most as many nonnegative `k`-sums as a family has members, and loses on few of its members, then its
nonnegative `k`-sums are that family. -/
theorem stability {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (j₀ : ℕ) : ∃ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, (2 + ε) * k ≤ n → ε * n ≤ k →
    ∀ τ : Kind, τ.j ≤ j₀ → τ.Q n k → ∀ J : Finset (Fin n), #J = τ.j → ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i →
      #(wins k x) ≤ #(fam k τ.R J) → dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ τ.R) ≤ η → wins k x = fam k τ.R J := by
  classical
  -- the constants
  obtain ⟨h, h0, reach⟩ := reach (ε := ε / 4) (by positivity) (by linarith)
  have d2 : 0 < 2 + ε / 2 := by positivity
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, t₁ = 1 / (2 + ε / 2) := ⟨_, rfl⟩
  have t₁0 : 0 < t₁ := by rw [ht₁]; positivity
  have t₁1 : t₁ < 1 / 2 := by rw [ht₁]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂, ε₂ = (1 / 2 - t₁) / 2 := ⟨_, rfl⟩
  have ε₂0 : 0 < ε₂ := by linarith
  set c := ε / 2 with hc
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 1 := by linarith
  set C := 2 ^ j₀ / c ^ j₀ with hC
  obtain ⟨η₁, η₁0, gap⟩ := small_gap (t := t₁ + ε₂) (ε := ε₂) (h := h) (C := C) (by linarith) (by linarith) ε₂0 h0 (by positivity)
  refine ⟨η₁ * c ^ j₀ / 2, by positivity, 4 * j₀ + 4 + ⌈2 * j₀ / ε⌉₊ + ⌈1 / ε₂ ^ 2⌉₊, fun k hk n hn hn' τ hj hQ J hJ x hx hcount hdens => ?_⟩
  set j := τ.j
  -- sizes
  have k1 : (4 * j₀ + 4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 * j₀ + 4 ≤ k)
  have k2 : 2 * j₀ / ε ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * (j₀ : ℝ) / ε⌉₊ ≤ k))
  have k3 : 1 / ε₂ ^ 2 ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / ε₂ ^ 2⌉₊ ≤ k))
  rw [div_le_iff₀ hε] at k2
  rw [div_le_iff₀ (by positivity)] at k3
  have j0R : (0 : ℝ) ≤ j₀ := Nat.cast_nonneg _
  have jR : (j : ℝ) ≤ j₀ := by exact_mod_cast hj
  have k0 : (0 : ℝ) < k := by linarith
  have n0 : (0 : ℝ) < n := by nlinarith
  have hn2 : 2 * k + 2 * j₀ ≤ n := by
    have : (2 * k + 2 * j₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set Ω : Finset (Fin n) := Jᶜ with hΩ
  have cΩ : #Ω = n - j := by rw [card_compl, hJ, Fintype.card_fin]
  have cΩR : (#Ω : ℝ) = n - j := by rw [cΩ, Nat.cast_sub (by omega)]
  have hd : Disjoint J Ω := disjoint_compl_right
  have hU : J ∪ Ω = univ := union_compl J
  let W : Finset (Fin n) → Prop := fun S => 0 ≤ ∑ i ∈ S, x i
  let φ : Finset (Fin n) → ℝ := fun D => lmean Ω (k - #D) (chi fun S => ¬W (D ∪ S))
  let ψ : Finset (Fin n) → ℝ := fun D => lmean Ω (k - #D) (chi fun S => W (D ∪ S))
  let B : Finset (Fin n) → ℝ := fun D => ((#Ω).choose (k - #D) : ℕ)
  have fit : ∀ D : Finset (Fin n), k - #D ≤ #Ω := fun D => by omega
  have B0 : ∀ D, 0 < B D := fun D => choose_cast_pos (fit D)
  have φ0 : ∀ D, 0 ≤ φ D := fun D => lmean_nonneg fun S _ _ => chi_nonneg _ _
  have ψ0 : ∀ D, 0 ≤ ψ D := fun D => lmean_nonneg fun S _ _ => chi_nonneg _ _
  have φψ : ∀ D, ψ D = 1 - φ D := fun D => by
    rw [eq_sub_iff_add_eq, ← lmean_add, ← lmean_const (fit D) (1 : ℝ)]
    exact lmean_congr fun S _ _ => by unfold chi; by_cases h : W (D ∪ S) <;> simp [h]
  -- the pattern of a union
  have pat : ∀ D ⊆ J, ∀ S ⊆ Ω, (D ∪ S) ∩ J = D := fun D hD S hS => by
    rw [union_inter_distrib_right, inter_eq_left.2 hD, disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hS hd.symm), union_empty]
  have split : ∀ F : Finset (Fin n) → ℝ, ∑ S ∈ powersetCard k univ, F S = ∑ D ∈ J.powerset, lmean Ω (k - #D) (fun S => F (D ∪ S)) * B D := fun F => by
    rw [← hU, sum_patterns J Ω hd (by omega)]
    exact sum_congr rfl fun D _ => sum_eq_lmean (fit D) _
  -- the count
  have cw : (#(wins k x) : ℝ) = ∑ D ∈ J.powerset, ψ D * B D := by rw [card_wins, split]; rfl
  have cf : (#(fam k τ.R J) : ℝ) = ∑ D ∈ J.powerset with #D ∈ τ.R, B D := by
    have : (#(fam k τ.R J) : ℝ) = ∑ S ∈ powersetCard k univ, if #(S ∩ J) ∈ τ.R then (1 : ℝ) else 0 := by
      rw [fam, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [this, split, sum_filter]
    refine sum_congr rfl fun D hD => ?_
    have : lmean Ω (k - #D) (fun S => if #((D ∪ S) ∩ J) ∈ τ.R then (1 : ℝ) else 0) = if #D ∈ τ.R then 1 else 0 := by
      rw [← lmean_const (fit D) (if #D ∈ τ.R then (1 : ℝ) else 0)]
      exact lmean_congr fun S hS _ => by rw [pat D (mem_powerset.1 hD) S hS]
    rw [this]; split_ifs <;> ring
  have cn : (n.choose k : ℝ) = ∑ D ∈ J.powerset, B D := by
    have := split fun _ => 1
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [this]; exact sum_congr rfl fun D _ => by rw [lmean_const (fit D), one_mul]
  have N0 : (0 : ℝ) < n.choose k := choose_cast_pos (by omega)
  have Bn : ∀ D ∈ J.powerset, B D ≤ n.choose k := fun D hD => by rw [cn]; exact single_le_sum (f := B) (fun D _ => (B0 D).le) hD
  have Bc : ∀ D ⊆ J, c ^ j₀ * n.choose k ≤ B D := fun D hD => by
    have e1 : #D ≤ j := hJ ▸ card_le_card hD
    have := choose_lower c0.le (n := n) (k := k) j (#D) e1 (by nlinarith) (by nlinarith)
    simp only [B]; rw [cΩ]
    refine le_trans ?_ this
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0.le c1 hj) N0.le
  have loses : ∀ E ∈ J.powerset, #E ∉ τ.R → ψ E * B E ≤ ∑ D ∈ J.powerset with #D ∈ τ.R, φ D * B D := fun E hE hER => by
    have h1 : (#(wins k x) : ℝ) ≤ #(fam k τ.R J) := by exact_mod_cast hcount
    rw [cw, cf, ← sum_filter_add_sum_filter_not J.powerset (fun D => #D ∈ τ.R)] at h1
    have h2 : ψ E * B E ≤ ∑ D ∈ J.powerset with ¬#D ∈ τ.R, ψ D * B D :=
      single_le_sum (f := fun D => ψ D * B D) (fun D _ => mul_nonneg (ψ0 D) (B0 D).le) (mem_filter.2 ⟨hE, hER⟩)
    have h3 : ∑ D ∈ J.powerset with #D ∈ τ.R, φ D * B D = ∑ D ∈ J.powerset with #D ∈ τ.R, B D - ∑ D ∈ J.powerset with #D ∈ τ.R, ψ D * B D := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun D _ => by rw [φψ D]; ring
    linarith
  -- the main step
  suffices main : ∀ D ⊆ J, #D ∈ τ.R → φ D = 0 by
    refine (eq_of_subset_of_card_le (fun S hS => ?_) hcount).symm
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨h1, ?_⟩
    have e : S ∩ J ∪ S ∩ Ω = S := by rw [← inter_union_distrib_left, hU, inter_univ]
    have c1 : #(S ∩ J) + #(S ∩ Ω) = k := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)), e, (mem_powersetCard.1 h1).2]
    have z := chi_zero (main (S ∩ J) inter_subset_right h2) (mem_powersetCard.2 ⟨inter_subset_right, by omega⟩ : S ∩ Ω ∈ powersetCard (k - #(S ∩ J)) Ω)
    rw [not_not, e] at z
    exact z
  by_contra hcon
  push Not at hcon
  obtain ⟨D₀, hD₀, hD₀R, hφ⟩ := hcon
  obtain ⟨D, hD, hmax⟩ := exists_max_image (J.powerset.filter fun D => #D ∈ τ.R) φ ⟨D₀, mem_filter.2 ⟨mem_powerset.2 hD₀, hD₀R⟩⟩
  obtain ⟨hDJ, hDR⟩ := mem_filter.1 hD
  have hDJ := mem_powerset.1 hDJ
  have up : 0 < φ D := lt_of_lt_of_le (lt_of_le_of_ne (φ0 D₀) (Ne.symm hφ)) (hmax D₀ (mem_filter.2 ⟨mem_powerset.2 hD₀, hD₀R⟩))
  refine up.ne' ?_
  have dj : #D ≤ j := hJ ▸ card_le_card hDJ
  have djR : (#D : ℝ) ≤ j := by exact_mod_cast dj
  have d0R : (0 : ℝ) ≤ #D := Nat.cast_nonneg _
  -- the losing pattern `E`
  set L := J \ D
  have cL : #L = j - #D := by rw [card_sdiff_of_subset hDJ, hJ]
  set M : ℝ := n - j - k + #D with hM
  have M1 : (1 + ε / 2) * k ≤ M := by rw [hM]; linarith
  have M2 : M ≤ n := by rw [hM]; linarith
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) M1
  have Mk : (k : ℝ) ≤ M := le_trans (by nlinarith) M1
  obtain ⟨q1, q2⟩ := hQ (#D) hDR dj
  obtain ⟨E, hEL, hER, hE⟩ := exists_E L x (fun e => (k - e : ℝ) / M) (R := τ.R)
    (fun e _ => by rw [div_le_one M0]; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) (by rw [cL]; exact q1) (by rw [cL]; exact q2)
  have hEJ : E ⊆ J := hEL.trans sdiff_subset
  have ej : #E ≤ j := hJ ▸ card_le_card hEJ
  have ejR : (#E : ℝ) ≤ j := by exact_mod_cast ej
  have e0R : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
  have ck : ((k - #E : ℕ) : ℝ) = k - #E := Nat.cast_sub (by omega)
  have ckD : ((k - #D : ℕ) : ℝ) = k - #D := Nat.cast_sub (by omega)
  -- wins of `E` against losses of `D`
  have vu : ψ E ≤ C * φ D := by
    have h1 := loses E (mem_powerset.2 hEJ) hER
    have h2 : ∑ D' ∈ J.powerset with #D' ∈ τ.R, φ D' * B D' ≤ 2 ^ j₀ * (φ D * n.choose k) := by
      calc _ ≤ ∑ D' ∈ J.powerset with #D' ∈ τ.R, φ D * n.choose k := sum_le_sum fun D' hD' =>
            mul_le_mul (hmax D' hD') (Bn D' (mem_filter.1 hD').1) (B0 D').le (φ0 D)
        _ = #(J.powerset.filter fun D' => #D' ∈ τ.R) * (φ D * n.choose k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          gcongr
          have := card_le_card (filter_subset (fun D' => #D' ∈ τ.R) J.powerset)
          rw [card_powerset, hJ] at this
          exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) hj)
    have h3 := mul_le_mul_of_nonneg_left (Bc E hEJ) (ψ0 E)
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < c ^ j₀ * n.choose k)
    calc ψ E * (c ^ j₀ * n.choose k) ≤ 2 ^ j₀ * (φ D * n.choose k) := h3.trans (h1.trans h2)
      _ = _ := by rw [hC]; field_simp
  have us : φ D < η₁ := by
    have h1 : φ D * B D ≤ η₁ * c ^ j₀ / 2 * n.choose k := by
      have e1 : dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ τ.R) * n.choose k = ∑ S ∈ powersetCard k univ, chi (fun S => ¬W S ∧ #(S ∩ J) ∈ τ.R) S :=
        dens_mul (by omega) _
      have e2 : φ D * B D ≤ ∑ S ∈ powersetCard k univ, chi (fun S => ¬W S ∧ #(S ∩ J) ∈ τ.R) S := by
        rw [split]
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun D => lmean Ω (k - #D) (fun S => chi (fun S => ¬W S ∧ #(S ∩ J) ∈ τ.R) (D ∪ S)) * B D)
          (fun D _ => mul_nonneg (lmean_nonneg fun S _ _ => chi_nonneg _ _) (B0 D).le) (mem_powerset.2 hDJ))
        congr 1
        exact lmean_congr fun S hS _ => chi_congr (by rw [pat D hDJ S hS]; exact ⟨fun h => ⟨h, hDR⟩, fun h => h.1⟩)
      rw [← e1] at e2
      exact e2.trans (by gcongr)
    have h2 := mul_le_mul_of_nonneg_left (Bc D hDJ) (φ0 D)
    have h3 : φ D * (c ^ j₀ * n.choose k) ≤ η₁ / 2 * (c ^ j₀ * n.choose k) := (h2.trans h1).trans (le_of_eq (by ring))
    have := le_of_mul_le_mul_right h3 (by positivity)
    linarith
  -- a loss with `D` forces wins with `E`
  have joint : h * φ D ≤ lmean Ω (k - #D) (fun S => chi (fun S => ¬W (D ∪ S)) S * lmean (Ω \ S) (k - #E) (chi fun T => W (E ∪ T))) := by
    simp only [φ]
    rw [← lmean_mul]
    refine lmean_mono fun S hS hcS => ?_
    by_cases hl : W (D ∪ S)
    · have : chi (fun S => ¬W (D ∪ S)) S = 0 := by simp [chi, hl]
      rw [this]; simp
    have : chi (fun S => ¬W (D ∪ S)) S = 1 := by simp [chi, hl]
    rw [this, mul_one, one_mul]
    have cS : (#(Ω \ S) : ℝ) = M := by
      rw [card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS), cΩR, hcS, ckD, hM]; ring
    have r := reach (Ω \ S) (k - #E) x (by
        have : (2 : ℝ) ≤ #(Ω \ S) := by rw [cS]; linarith
        exact_mod_cast this)
      (by rw [cS, ck]; nlinarith) (by rw [cS, ck]; nlinarith)
    refine r.trans (lmean_mono fun T hT hcT => ?_)
    have imp : ((k - #E : ℕ) : ℝ) / #(Ω \ S) * ∑ i ∈ Ω \ S, x i ≤ ∑ i ∈ T, x i → W (E ∪ T) := fun hT' => by
      simp only [W]
      have dD : Disjoint D S := disjoint_of_subset_left hDJ (disjoint_of_subset_right hS hd)
      have dE : Disjoint E T := disjoint_of_subset_left hEJ (disjoint_of_subset_right (hT.trans sdiff_subset) hd)
      rw [sum_union dE]
      have l1 : ∑ i ∈ D, x i + ∑ i ∈ S, x i < 0 := by rw [← sum_union dD]; exact not_le.1 hl
      have l2 := sum_add_sum_compl J x
      have l3 := sum_sdiff hS (f := x)
      have l4 := sum_sdiff hDJ (f := x)
      have l5 : -∑ i ∈ L, x i ≤ ∑ i ∈ Ω \ S, x i := by simp only [L]; linarith
      rw [cS, ck] at hT'
      have θ0 : 0 ≤ (k - #E : ℝ) / M := div_nonneg (by linarith) M0.le
      have := mul_le_mul_of_nonneg_left l5 θ0
      linarith
    unfold chi
    split_ifs with g1 g2
    · exact le_rfl
    · exact absurd (imp g1) g2
    · exact zero_le_one
    · exact le_rfl
  have kN : (k : ℝ) ≤ (t₁ + ε₂ - ε₂) * #Ω := by
    have e : (k : ℝ) * c = k * ε / 2 := by rw [hc]; ring
    rw [add_sub_cancel_right, cΩR, ht₁, one_div_mul_eq_div, le_div_iff₀ d2]; linarith
  refine gap Ω (k - #D) (k - #E) (chi fun S => ¬W (D ∪ S)) (chi fun T => W (E ∪ T)) ?_ ?_ ?_ (fun _ => chi_nonneg _ _) (fun _ => chi_le_one _ _)
    (fun _ => chi_nonneg _ _) (fun _ => chi_le_one _ _) joint vu us
  · have : (k : ℝ) ≤ #Ω := by rw [cΩR]; linarith
    nlinarith [sq_nonneg ε₂]
  · rw [ckD]; linarith
  · rw [ck]; linarith

end AK
