import AK.FindSound
import AK.Tab
import AK.Gap

/-!
# From the two first nodes to all lists

The largest weight is made `1` or `-1`. If the rest is large, one entry of the table gives the bound: it is above the target, hence above `g₀`,
and so it is valid already for lists of `n + 1` weights.
-/

namespace AK

open Finset Real KSums

noncomputable section

variable {C : SB} {p S t : ℝ} {n : ℕ}

lemma InZone.of_smul {κ c : ℝ} {τ : Kind} (hc : 0 < c) {l : List ℝ} (h : InZone p κ τ (l.map (c * ·))) : InZone p κ τ l := by
  obtain ⟨a, r, H, θ, lam, s, G, hp, H0, hr, G1, G2, hθ, hl, ok⟩ := h
  have c' := inv_pos.2 hc
  have o : ∀ A, off p (fun i => c⁻¹ * a i) A = c⁻¹ * off p a A := fun A => by unfold off; rw [← mul_sum, ← mul_sum]; ring
  refine ⟨fun i => c⁻¹ * a i, r.map (c⁻¹ * ·), c⁻¹ * H, θ, lam, s, G, ?_, mul_pos c' H0, ?_, G1, G2, fun A hA => ?_, fun A hA => ?_, ok⟩
  · have := hp.map (c⁻¹ * ·)
    rw [List.map_map, List.map_append, List.map_ofFn] at this
    have e : (fun x => c⁻¹ * x) ∘ (fun x => c * x) = id := by funext x; simp [hc.ne']
    rwa [e, List.map_id] at this
  · rw [sq2_smul, mul_pow]; have := mul_le_mul_of_nonneg_left hr (sq_nonneg c⁻¹); linarith
  · rw [o]; have := mul_le_mul_of_nonneg_left (hθ A hA) c'.le; linarith
  · rw [o]; have := mul_le_mul_of_nonneg_left (hl A hA) c'.le; linarith

lemma Fine.of_smul {c : ℝ} (hc : 0 < c) {l : List ℝ} (h : Fine p t (l.map (c * ·))) : Fine p t l := by
  rcases h with h | ⟨τ, h1, h2⟩
  · left; have := pr_smul p hc l 0; rw [mul_zero] at this; rwa [← this]
  · exact Or.inr ⟨τ, h1, h2.of_smul hc⟩

/-- One entry of the table at offset 0, above `g₀`, for a list of `n + 1` weights. -/
lemma entG_le (hC : C.Ok p S t n) {g₀ i : ℕ} (hT : nth C.W i = 0 ∨ TabG p C.g g₀ (n + 1) (1 + (nth C.h i / S) ^ 2) (nth C.W i)) (hg : g₀ < fld (nth C.W i) C.g.I₀)
    {l : List ℝ} (hn : l.length ≤ n + 1) (hl : ∀ v ∈ l, v ^ 2 * (1 + (nth C.h i / S) ^ 2) ≤ sq2 l) : (fld (nth C.W i) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0 := by
  rcases hT with hW | hW
  · rw [hW, fld_zero] at hg; omega
  rcases (sq2_nonneg l).eq_or_lt with hs | hs
  · rw [pr_zeros p (fun w hw => eq_zero_of_sq2 hs.symm hw), ind, ite_eq_left (Set.mem_Ici.2 (le_refl (0 : ℝ))), div_le_one (by norm_num)]
    exact_mod_cast (fld_lt _ _).le
  · have ρ0 : 0 < √(sq2 l) := sqrt_pos.2 hs
    have ρ2 : √(sq2 l) ^ 2 = sq2 l := sq_sqrt hs.le
    generalize √(sq2 l) = ρ at ρ0 ρ2
    rw [pr_scaled p ρ0, zero_div]
    refine (hW _ (by rwa [List.length_map]) (by rw [sq2_smul, ← ρ2]; field_simp) (fun v hv => ?_) _ hC.hg 0 (by simp)).resolve_left (by omega)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := hl u hu
    rw [mul_pow, mul_assoc, inv_pow, inv_mul_le_iff₀ (by positivity), ρ2, mul_one]; exact this

/-- **Soundness of the search**, from the two first nodes, for lists of `n + 1` weights. -/
theorem SB.sound_of (hC : C.Ok p S t n) (hp : 0 < p) {g₀ m j : ℕ} (h : C.top g₀ m j = true) (h4 : C.Cl (root true m)) (h5 : C.Cl (root false m))
    (hT : nth C.W j = 0 ∨ TabG p C.g g₀ (n + 1) (1 + (nth C.h j / S) ^ 2) (nth C.W j)) (l : List ℝ) (hn : l.length ≤ n + 1) : Fine p t l := by
  have S0 := hC.b.S0
  have eS := hC.b.eS
  unfold SB.top at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, -⟩ := h
  have h0 := Nat.le_of_ble_eq_true h0
  have h1 : C.T < fld (nth C.W j) C.g.I₀ := blt_lt h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h2 : (nth C.h j : ℝ) * nth C.h j ≤ m * (S * S) := by rw [eS]; generalize SS = N at h2 ⊢; exact_mod_cast h2
  by_cases hl0 : ∀ v ∈ l, v = 0
  · refine mean_fine hC h1 (entG_le hC hT (by omega) hn fun v hv => ?_)
    rw [hl0 v hv]; simpa using sq2_nonneg l
  push Not at hl0
  obtain ⟨x₀, hx₀, x0⟩ := hl0
  obtain ⟨x, r, hp', hm⟩ := exists_max_abs (List.ne_nil_of_mem hx₀)
  have xp : 0 < |x| := (abs_pos.2 x0).trans_le (hm x₀ hx₀)
  by_cases big : sq2 r ≤ m * x ^ 2
  · refine Fine.of_smul (inv_pos.2 xp) (Fine.perm ?_ (hp'.symm.map _))
    have len : r.length + 1 ≤ n + 1 := by have := hp'.length_eq; rw [List.length_cons] at this; omega
    rw [List.map_cons]
    have r1 : ∀ v ∈ r.map (|x|⁻¹ * ·), |v| ≤ 1 := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ xp, mul_one]; exact hm u (hp'.symm.subset (List.mem_cons_of_mem _ hu))
    have t2 : sq2 (r.map (|x|⁻¹ * ·)) * S ≤ (m * SS : ℕ) := by
      rw [sq2_smul, Nat.cast_mul, ← eS, inv_pow, sq_abs]
      gcongr
      rw [inv_mul_le_iff₀ (by rw [← sq_abs]; positivity)]; linarith
    have t1 : ((0 : ℕ) : ℝ) ≤ sq2 (r.map (|x|⁻¹ * ·)) * S := by rw [Nat.cast_zero]; exact mul_nonneg (sq2_nonneg _) S0.le
    have ch : ∀ s, Ch S [⟨s, SS, SS⟩] [1] 1 := fun s => ⟨le_rfl, by rw [one_mul, eS], by rw [one_mul, eS], le_rfl⟩
    have one : (1 : ℝ) * S ≤ (SS : ℕ) := by rw [one_mul, eS]
    have ln : ∀ y : ℝ, ([y] ++ r.map (|x|⁻¹ * ·)).length ≤ n + 1 := fun y => by simpa using len
    rcases le_total 0 x with sx | sx
    · have g := h4 p S t n hC hp [] trivial [1] 1 _ zero_le_one (ch true) one r1 t1 t2 (ln 1)
      have e : |x|⁻¹ * x = 1 := by rw [abs_of_nonneg sx] at xp ⊢; exact inv_mul_cancel₀ xp.ne'
      rw [e]; exact g
    · have g := h5 p S t n hC hp [] trivial [1] 1 _ zero_le_one (ch false) one r1 t1 t2 (ln (-1))
      have xn : x ≠ 0 := fun h => by rw [h, abs_zero] at xp; exact lt_irrefl _ xp
      have e : |x|⁻¹ * x = -1 := by rw [abs_of_nonpos sx]; field_simp
      rw [e]; exact g
  · refine mean_fine hC h1 (entG_le hC hT (by omega) hn fun v hv => ?_)
    have e : sq2 l = x ^ 2 + sq2 r := by rw [sq2_perm hp', sq2_cons]
    have v2 : v ^ 2 ≤ x ^ 2 := sq_le_sq.2 (hm v hv)
    have hj : ((nth C.h j : ℝ) / S) ^ 2 ≤ m := by rw [div_pow, div_le_iff₀ (by positivity)]; linarith
    calc v ^ 2 * (1 + (nth C.h j / S) ^ 2) ≤ x ^ 2 * (1 + m) := by gcongr
      _ ≤ sq2 l := by rw [e]; linarith [not_le.1 big]

/-- **One bias, all lists**, by induction on the number of weights. The table for lists of `n` weights needs `g₀` for shorter lists, and `g₀` is at most `low p`. -/
theorem SB.all (h1 : 1 / 3 < p) (h2 : p < 1 / 2) {g₀ m j K : ℕ} (hC : ∀ n, (∀ k, nth C.W k = 0 ∨ TabVal p C.g n (1 + (nth C.h k / S) ^ 2) (nth C.W k)) → C.Ok p S t n)
    (hW : ∀ k, K < k → nth C.W k = 0) (hG : 0 < C.g.G) (tab : ∀ n, (∀ m < n, Low p g₀ m) → ∀ k ≤ K, TabG p C.g g₀ n (1 + (nth C.h k / S) ^ 2) (nth C.W k))
    (hg : (g₀ : ℝ) / 65536 ≤ low p) (ht : low p ≤ t) (h : C.top g₀ m j = true) (h4 : C.Cl (root true m)) (h5 : C.Cl (root false m)) (l : List ℝ) : Fine p t l := by
  have p0 : 0 < p := by linarith
  have key : ∀ {l : List ℝ}, Fine p t l → low p ≤ pr p l 0 := fun {l} h => by
    rcases h with h | ⟨τ, a, b⟩
    · exact ht.trans h.le
    · exact (low_le_prob h1 h2 a).trans (b.le h1 h2 (by positivity))
  have tabs : ∀ n, (∀ m < n, Low p g₀ m) → ∀ k, nth C.W k = 0 ∨ TabG p C.g g₀ n (1 + (nth C.h k / S) ^ 2) (nth C.W k) := fun n hn k => by
    rcases Nat.lt_or_ge K k with c | c
    · exact Or.inl (hW k c)
    · exact Or.inr (tab n hn k c)
  have main : ∀ n, (∀ m ≤ n, Low p g₀ m) → ∀ l : List ℝ, l.length ≤ n + 1 → Fine p t l := fun n hn l hl => by
    have ok := hC n fun k => (tabs n (fun m hm => hn m hm.le) k).imp id fun h => h.full p0.le (by linarith) hG (hn n le_rfl)
    exact SB.sound_of ok p0 h h4 h5 (tabs (n + 1) (fun m hm => hn m (by omega)) j) l hl
  have zero : Low p g₀ 0 := fun l hl => by
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
    have : pr p [] 0 = 1 := by simp [pr, ex]
    rw [this]
    exact hg.trans ((low_le_prob h1 h2 (τ := kT) (by unfold admittedAt; split_ifs <;> simp)).trans (prob_le_one p0.le (by linarith)))
  have all : ∀ n, ∀ m ≤ n, Low p g₀ m := fun n => by
    induction n with
    | zero => intro m hm; rw [Nat.le_zero.1 hm]; exact zero
    | succ n ih =>
      intro m hm l hl
      exact hg.trans (key (main n ih l (hl.trans hm)))
  exact main l.length (all _) l (Nat.le_succ _)

end

end AK
