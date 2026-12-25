import AK.NearTwo

/-!
# Stability near `n = 2 k`
-/

namespace AK

open Finset hiding dens
open Real KSums

set_option maxHeartbeats 800000 in
/-- **Stability near `n = 2 k`.** -/
theorem near_two : ∃ η > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → (n : ℝ) ≤ (2 + 1 / 10 ^ 7) * k → ∀ J : Finset (Fin n), #J = 2 →
    ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(wins k x) ≤ (n - 2).choose k → dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ ({0} : Finset ℕ)) ≤ η →
      dens k (fun S => 0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∉ ({0} : Finset ℕ)) ≤ η → wins k x = fam k {0} J := by
  classical
  obtain ⟨h, h0, reach⟩ := reach (ε := 1 / 4) (by norm_num) (by norm_num)
  have m0 : 0 < min h (1 / 4000) := lt_min h0 (by norm_num)
  refine ⟨min h (1 / 4000) / 32, by positivity, 100, fun k hk n hn hn' J hJ x hx hcount hd1 hd2 => ?_⟩
  obtain ⟨i₁, i₂, hne, hJe⟩ := card_eq_two.1 hJ
  have kR : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have nR : (2 * k + 1 : ℝ) ≤ n := by exact_mod_cast hn
  have k0 : (0 : ℝ) < k := by linarith
  set Ω : Finset (Fin n) := Jᶜ with hΩ
  have cΩ : #Ω = n - 2 := by rw [card_compl, hJ, Fintype.card_fin]
  have cR : (#Ω : ℝ) = n - 2 := by rw [cΩ, Nat.cast_sub (by omega)]; norm_num
  have hJk : #J ≤ k := by omega
  have hJn : #J + k ≤ n := by omega
  let W : Finset (Fin n) → Prop := fun S => 0 ≤ ∑ i ∈ S, x i
  let v : Fin n → ℝ := fun i => lmean Ω (k - 1) (chi fun S => W ({i} ∪ S))
  set u := lmean Ω k (chi fun S => ¬W S) with hu
  have fk : k ≤ #Ω := by omega
  have fk1 : k - 1 ≤ #Ω := by omega
  have u0 : 0 ≤ u := lmean_nonneg fun S _ _ => chi_nonneg _ _
  have v0 : ∀ i, 0 ≤ v i := fun i => lmean_nonneg fun S _ _ => chi_nonneg _ _
  have N0 : (0 : ℝ) < n.choose k := choose_cast_pos (by omega)
  have low : ∀ e ≤ 2, 1 / 16 * (n.choose k : ℝ) ≤ (n - 2).choose (k - e) := fun e he => by
    have := choose_lower (c := 1 / 4) (by norm_num) (n := n) (k := k) 2 e he (by push_cast; linarith) (by push_cast; linarith)
    norm_num at this ⊢; linarith
  have us : u < min h (1 / 4000) := by
    have a := pattern_le hJk hJn (empty_subset J) (fun S => ¬W S) (fun S => ¬W S ∧ #(S ∩ J) ∈ ({0} : Finset ℕ)) fun S hS hl =>
      ⟨hl, by rw [pat_union (empty_subset J) hS]; simp⟩
    simp only [empty_union, card_empty, Nat.sub_zero, hJ] at a
    have b := mul_le_mul_of_nonneg_left (low 0 (by norm_num)) u0
    have c := mul_le_mul_of_nonneg_right hd1 N0.le
    have : u * (1 / 16) * n.choose k ≤ min h (1 / 4000) / 32 * n.choose k := by simp only [Nat.sub_zero] at b; linarith
    linarith [le_of_mul_le_mul_right this N0]
  have vs : ∀ i ∈ J, v i < h := fun i hi => by
    have hs : ({i} : Finset (Fin n)) ⊆ J := singleton_subset_iff.2 hi
    have a := pattern_le hJk hJn hs W (fun S => W S ∧ #(S ∩ J) ∉ ({0} : Finset ℕ)) fun S hS hl =>
      ⟨hl, by rw [pat_union hs hS]; simp⟩
    simp only [card_singleton, hJ] at a
    have b := mul_le_mul_of_nonneg_left (low 1 (by norm_num)) (v0 i)
    have c := mul_le_mul_of_nonneg_right hd2 N0.le
    have : v i * (1 / 16) * n.choose k ≤ min h (1 / 4000) / 32 * n.choose k := by linarith
    linarith [le_of_mul_le_mul_right this N0, min_le_left h (1 / 4000)]
  -- the total outside `J`
  obtain ⟨H, hH⟩ : ∃ H, H = ∑ i ∈ Ω, x i := ⟨_, rfl⟩
  have hs2 : x i₁ + x i₂ + H = 0 := by
    have := sum_add_sum_compl J x
    rw [hx, hJe, sum_pair hne, ← hJe] at this; rw [hH]; exact this
  -- the spread is at most a multiple of the total
  obtain ⟨V, hV⟩ : ∃ V, V = lmean Ω k fun S => (∑ i ∈ S, x i - k / #Ω * ∑ i ∈ Ω, x i) ^ 2 := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact lmean_nonneg fun _ _ _ => sq_nonneg _
  have s4 : (√V / 64) ^ 2 * 4096 = V := by rw [div_pow, sq_sqrt V0]; ring
  have r1 : (k : ℝ) / #Ω ≤ 1 := by rw [cR, div_le_one (by linarith)]; linarith
  have r2 : 0 < (k : ℝ) / #Ω := by rw [cR]; exact div_pos k0 (by linarith)
  have st : √V / 64 ≤ k / #Ω * H := by
    by_contra hc
    push Not at hc
    have b := below_mean Ω k x (by omega) (by rw [cR]; linarith) (by rw [cR]; linarith) (√V / 64) (by positivity) (by rw [s4, hV])
    have : lmean Ω k (chi fun S => ∑ i ∈ S, x i ≤ k / #Ω * ∑ i ∈ Ω, x i - √V / 64) ≤ u := lmean_mono fun S _ _ => by
      unfold chi; split_ifs with g1 g2
      · exact le_rfl
      · exact absurd (fun hw : W S => by have hw : 0 ≤ ∑ i ∈ S, x i := hw; rw [← hH] at g1; linarith) g2
      · exact zero_le_one
      · exact le_rfl
    linarith [min_le_right h (1 / 4000)]
  have H0 : 0 ≤ H := by
    have : 0 ≤ k / #Ω * H := le_trans (by positivity) st
    exact nonneg_of_mul_nonneg_right this r2
  have sH : √V / 64 ≤ H := st.trans (mul_le_of_le_one_left H0 r1)
  have VH : V ≤ 4096 * H ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) sH 2
    linarith
  set μ := (∑ i ∈ Ω, x i) / #Ω with hμ
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = ∑ i ∈ Ω, (x i - μ) ^ 2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T2 := by rw [hT2]; exact sum_nonneg fun _ _ => sq_nonneg _
  have TH : T2 ≤ 21846 * H ^ 2 := by
    have e := var_eq (Ω := Ω) (a := k) x fk (by omega)
    rw [← hV, ← hT2] at e
    have : 3 / 16 ≤ k * ((#Ω : ℝ) - k) / (#Ω * (#Ω - 1)) := by
      rw [cR, le_div_iff₀ (mul_pos (by linarith) (by linarith))]
      nlinarith
    have := mul_le_mul_of_nonneg_right this T0
    linarith [sq_nonneg H]
  -- the two weights
  have ck : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have q : 0.49 ≤ ((k - 1 : ℕ) : ℝ) / #Ω := by rw [cR, ck, le_div_iff₀ (by linarith)]; norm_num at hn' ⊢; linarith
  have xlt : ∀ i ∈ J, x i < -(((k - 1 : ℕ) : ℝ) / #Ω * H) := fun i hi => by
    by_contra hc
    push Not at hc
    have r := reach Ω (k - 1) x (by omega) (by rw [cR, ck]; linarith) (by rw [cR, ck]; linarith)
    have : lmean Ω (k - 1) (chi fun S => ((k - 1 : ℕ) : ℝ) / #Ω * ∑ i ∈ Ω, x i ≤ ∑ i ∈ S, x i) ≤ v i := lmean_mono fun S hS _ => by
      unfold chi; split_ifs with g1 g2
      · exact le_rfl
      · refine absurd ?_ g2
        change 0 ≤ ∑ j ∈ {i} ∪ S, x j
        rw [sum_union (disjoint_singleton_left.2 fun h => (mem_compl.1 (hS h)) hi), sum_singleton]
        rw [← hH] at g1; linarith
      · exact zero_le_one
      · exact le_rfl
    linarith [vs i hi]
  have m1 : i₁ ∈ J := by simp [hJe]
  have m2 : i₂ ∈ J := by simp [hJe]
  have Hp : 0 < H := by
    rcases H0.eq_or_lt with z | z
    · have a := xlt i₁ m1; have b := xlt i₂ m2
      rw [← z, mul_zero, neg_zero] at a b; linarith
    · exact z
  have xge : ∀ i ∈ J, -(0.51 * H) ≤ x i := fun i hi => by
    have qH := mul_le_mul_of_nonneg_right q H0
    have a := xlt i₁ m1; have b := xlt i₂ m2
    rw [hJe, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> linarith
  -- a loss forces wins
  have uv : ∀ i ∈ J, 0.9 * u ≤ v i := fun i hi => by
    have step : 0.9 * u ≤ lmean Ω k fun S => lmean (Ω \ S) (k - 1) (chi fun T => W ({i} ∪ T)) := by
      rw [hu, ← lmean_mul]
      refine lmean_mono fun S hS hcS => ?_
      by_cases hl : W S
      · have : chi (fun S => ¬W S) S = 0 := by simp [chi, hl]
        rw [this, mul_zero]; exact lmean_nonneg fun _ _ _ => chi_nonneg _ _
      have : chi (fun S => ¬W S) S = 1 := by simp [chi, hl]
      rw [this, mul_one]
      have cN : #(Ω \ S) = n - 2 - k := by rw [card_sdiff_of_subset hS, cΩ, hcS]
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = n - 2 - k := ⟨_, rfl⟩
      have cM : (#(Ω \ S) : ℝ) = M := by rw [cN, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hM]; norm_num
      have M1 : (k : ℝ) - 1 ≤ M := by rw [hM]; linarith
      have M2 : M ≤ (1 + 1 / 10 ^ 7) * k - 2 := by rw [hM]; linarith
      have fT : k - 1 ≤ #(Ω \ S) := by omega
      have hl : ∑ i ∈ S, x i < 0 := not_le.1 hl
      have sR : H ≤ ∑ i ∈ Ω \ S, x i := by have := sum_sdiff hS (f := x); rw [← hH] at this; linarith
      have θ1 : 0.99 ≤ ((k - 1 : ℕ) : ℝ) / M := by rw [ck, le_div_iff₀ (by linarith)]; norm_num at M2 ⊢; linarith
      let Z : Finset (Fin n) → ℝ := fun T => ∑ j ∈ T, x j + x i
      have hm : lmean (Ω \ S) (k - 1) Z = ((k - 1 : ℕ) : ℝ) / M * ∑ j ∈ Ω \ S, x j + x i := by
        rw [lmean_add, lmean_const fT, mean_lin x fT, cM]
      have hd : H / 4 ≤ ((k - 1 : ℕ) : ℝ) / M * ∑ j ∈ Ω \ S, x j + x i := by
        have := mul_le_mul θ1 sR H0 (by linarith)
        linarith [xge i hi]
      have hv : lmean (Ω \ S) (k - 1) (fun T => (Z T - (((k - 1 : ℕ) : ℝ) / M * ∑ j ∈ Ω \ S, x j + x i)) ^ 2) ≤ H ^ 2 / 144 := by
        have h1 := var_le (Ω := Ω \ S) (a := k - 1) (fun j => x j - μ) fT (by omega)
        rw [cM] at h1
        have e : lmean (Ω \ S) (k - 1) (fun T => (Z T - (((k - 1 : ℕ) : ℝ) / M * ∑ j ∈ Ω \ S, x j + x i)) ^ 2) =
            lmean (Ω \ S) (k - 1) (fun T => (∑ j ∈ T, (x j - μ) - ((k - 1 : ℕ) : ℝ) / M * ∑ j ∈ Ω \ S, (x j - μ)) ^ 2) := lmean_congr fun T _ hcT => by
          have M0 : M ≠ 0 := by linarith
          simp only [Z]
          rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hcT, nsmul_eq_mul, nsmul_eq_mul, cM]
          congr 1; field_simp; ring
        rw [e]
        refine h1.trans ?_
        have h2 : ∑ j ∈ Ω \ S, (x j - μ) ^ 2 ≤ 21846 * H ^ 2 :=
          (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _).trans (by rw [← hT2]; exact TH)
        have h3 : ((k - 1 : ℕ) : ℝ) * (M - (k - 1 : ℕ)) / (M * (M - 1)) ≤ 2 / 10 ^ 7 := by
          rw [ck, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
          have a1 : M - (k - 1) ≤ 1 / 10 ^ 7 * k := by linarith
          have a2 : (k - 1) * (M - (k - 1)) ≤ M * (1 / 10 ^ 7 * k) := mul_le_mul M1 a1 (by linarith) (by linarith)
          have a3 : 1 / 10 ^ 7 * (k : ℝ) ≤ 2 / 10 ^ 7 * (M - 1) := by linarith
          have a4 := mul_le_mul_of_nonneg_left a3 (by linarith : (0 : ℝ) ≤ M)
          linarith
        calc _ ≤ 2 / 10 ^ 7 * (21846 * H ^ 2) := mul_le_mul h3 h2 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
          _ ≤ _ := by nlinarith [sq_nonneg H]
      have c := cantelli_layer fT Z (by positivity : 0 < H / 4) hd (by positivity) hm hv
      have c9 : (H / 4) ^ 2 / ((H / 4) ^ 2 + H ^ 2 / 144) = 0.9 := by field_simp; norm_num
      rw [c9] at c
      refine c.trans (le_of_eq (lmean_congr fun T hT _ => chi_congr ?_))
      change 0 ≤ Z T ↔ 0 ≤ ∑ j ∈ {i} ∪ T, x j
      rw [sum_union (disjoint_singleton_left.2 fun h => (mem_compl.1 ((mem_sdiff.1 (hT h)).1)) hi), sum_singleton, add_comm]
    refine step.trans (le_of_eq ?_)
    have fl := flag_swap (Ω := Ω) (a := k) (b := k - 1) fun _ T => chi (fun T => W ({i} ∪ T)) T
    refine fl.trans (lmean_congr fun T hT hcT => lmean_const ?_ _)
    rw [card_sdiff_of_subset hT, hcT]; omega
  -- the count
  have cnt : (1 - u) * (n - 2).choose k + (v i₁ + v i₂) * (n - 2).choose (k - 1) ≤ (n - 2).choose k := by
    have h1 : (#(wins k x) : ℝ) ≤ (n - 2).choose k := by exact_mod_cast hcount
    rw [card_wins, split_patterns hJk hJn, hJ] at h1
    refine le_trans ?_ h1
    have sub : ({∅, {i₁}, {i₂}} : Finset (Finset (Fin n))) ⊆ J.powerset := by
      intro D hD; simp only [mem_insert, mem_singleton] at hD
      rcases hD with rfl | rfl | rfl <;> simp [m1, m2]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub fun D _ _ => mul_nonneg (lmean_nonneg fun S _ _ => chi_nonneg _ _) (Nat.cast_nonneg _))
    have n1 : (∅ : Finset (Fin n)) ∉ ({{i₁}, {i₂}} : Finset (Finset (Fin n))) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨(singleton_nonempty i₁).ne_empty.symm, (singleton_nonempty i₂).ne_empty.symm⟩
    have n2 : ({i₁} : Finset (Fin n)) ∉ ({{i₂}} : Finset (Finset (Fin n))) := by simpa using hne
    rw [sum_insert n1, sum_insert n2, sum_singleton]
    simp only [card_empty, card_singleton, Nat.sub_zero, empty_union]
    have e : lmean Ω k (fun S => chi (fun S => 0 ≤ ∑ i ∈ S, x i) S) = 1 - u := by
      rw [eq_sub_iff_add_eq, hu, ← lmean_add, ← lmean_const fk (1 : ℝ)]
      exact lmean_congr fun S _ _ => by unfold chi; by_cases h : W S <;> simp [W] at h <;> simp [W, h]
    rw [e]
    change _ = _ + (v i₁ * _ + v i₂ * _)
    ring
  have uz : u = 0 := by
    have b1 : (0 : ℝ) < (n - 2).choose (k - 1) := choose_cast_pos (by omega)
    have b2 : ((n - 2).choose k : ℝ) ≤ 1.1 * (n - 2).choose (k - 1) := by
      have e := Nat.choose_succ_right_eq (n - 2) (k - 1)
      rw [show k - 1 + 1 = k by omega] at e
      have e : ((n - 2).choose k : ℝ) * k = (n - 2).choose (k - 1) * (n - 2 - (k - 1) : ℕ) := by exact_mod_cast e
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ck] at e
      refine le_of_mul_le_mul_right ?_ k0
      rw [e]; push_cast
      have : (n : ℝ) - 2 - (k - 1) ≤ 1.1 * k := by norm_num at hn' ⊢; linarith
      nlinarith
    have b3 := mul_le_mul_of_nonneg_left b2 u0
    have b4 : 1.8 * u * (n - 2).choose (k - 1) ≤ (v i₁ + v i₂) * (n - 2).choose (k - 1) :=
      mul_le_mul_of_nonneg_right (by linarith [uv i₁ m1, uv i₂ m2]) b1.le
    have : 0.7 * u * (n - 2).choose (k - 1) ≤ 0 * (n - 2).choose (k - 1) := by linarith
    linarith [le_of_mul_le_mul_right this b1]
  refine (eq_of_subset_of_card_le (fun S hS => ?_) ?_).symm
  · obtain ⟨h1, h2⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨h1, ?_⟩
    have h3 : S ∩ J = ∅ := by simpa using h2
    have : S ⊆ Ω := fun i hi => mem_compl.2 fun hj => by have : i ∈ S ∩ J := mem_inter.2 ⟨hi, hj⟩; simp [h3] at this
    have z := chi_zero uz (mem_powersetCard.2 ⟨this, (mem_powersetCard.1 h1).2⟩)
    exact not_not.1 z
  · refine hcount.trans (le_of_eq ?_)
    rw [card_fam {0} hJ (by omega) (by decide)]; simp

end AK
