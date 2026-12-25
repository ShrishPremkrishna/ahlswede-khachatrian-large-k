import AK.LowRuns
import AK.Zone

/-!
# Biases just below `1/4`

For biases in `[.24, 1/4]` a signed halfspace through the mean has probability at least `p`, and close to `p` only if one bit nearly decides it (`low_gap`).
The computation is one box with the checker of the published theorem (`C00`, 30,612 nodes), and one source box (`S00`) for signed sums at the biases
`p / (1 - p)` in `[.315, 1/3]`. That checker is stated for biases from `1/4` on, but uses only `p (1 - p) ≥ 1/6`; `tab_low`, `good_low` and `starOK_low` repeat
three proofs of `KSums/Boxes` and `KSums/Zone` with `6/25` in place of `1/4`.
-/

namespace KSums

open Real

/-- `Runs.tab` for biases from `6/25` on. -/
theorem tab_low {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {p : ℝ} (h1 : (T.p₁ : ℝ) ≤ p * (SS : ℕ)) (h2 : p * (SS : ℕ) ≤ T.p₂)
    (p4 : 6 / 25 ≤ p) (p2 : p ≤ 1 / 2) (j n : ℕ) : nth T.W j = 0 ∨ TabVal p T.g n (1 + (nth T.h j / (SS : ℕ)) ^ 2) (nth T.W j) := by
  have half := Nat.le_of_ble_eq_true h.half
  have S0 : (0 : ℝ) < (SS : ℕ) := by norm_num [SS]
  have bias : Bias T.p₁ T.p₂ p (SS : ℕ) := ⟨S0, by unfold IsS; norm_num [SS], rfl, h1, h2, by omega⟩
  have hD : IsD ((DD : ℕ) : ℝ) := ⟨by norm_num [DD], rfl⟩
  have ok := BD.ok_of h.bd bias half hD (h.sine.err hD)
  have hv : 1 / 6 ≤ p * (1 - p) := by nlinarith
  have tab := TabData.sound ok (by linarith) p2 hv bias half h.small h.rows h.cant (Nat.le_of_ble_eq_true h.pos) h.base h.fits
  rcases Nat.lt_or_ge T.K j with k | k
  · exact Or.inl (nth_big' ((Nat.le_of_ble_eq_true h.len).trans k))
  · exact Or.inr (tab n j k)

/-- `Runs.good` for biases from `6/25` on. -/
theorem good_low {T : TabData} {d : BD} {br : List BRow} {N : ℕ} (h : Runs T d br N) {C : SC} {p t L : ℝ} {m j : ℕ} (hC : C = ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.L₁, C.s₁⟩)
    (h1 : (T.p₁ : ℝ) ≤ p * (SS : ℕ)) (h2 : p * (SS : ℕ) ≤ T.p₂) (p4 : 6 / 25 ≤ p) (p2 : p ≤ 1 / 2)
    (ht : t * 65536 < C.T + 1) (hL : (C.L₁ : ℝ) / 65536 ≤ L) (top : C.top m j = true) (run : C.Cl (root true m) ∧ C.Cl (root false m)) {s₁ : ℝ} (hs : C.S1 p s₁) (l : List ℝ) :
    Good p t L s₁ l := by
  have half := Nat.le_of_ble_eq_true h.half
  have S0 : (0 : ℝ) < (SS : ℕ) := by norm_num [SS]
  have bias : Bias T.p₁ T.p₂ p (SS : ℕ) := ⟨S0, by unfold IsS; norm_num [SS], rfl, h1, h2, by omega⟩
  have small := h.small
  unfold TabData.small at small
  simp only [Bool.and_eq_true] at small
  obtain ⟨⟨⟨g1, g2⟩, -⟩, -⟩ := small
  have hk : C.Ok p (SS : ℕ) t L := by
    rw [hC]
    exact ⟨bias, by linarith, p2, Nat.le_of_ble_eq_true g1, Nat.le_of_ble_eq_true g2, fun j n => tab_low h h1 h2 p4 p2 j n, ht, hL⟩
  exact SC.sound_of hk hs top run.1 run.2 l

set_option maxHeartbeats 1000000 in
/-- `starOK_of` for biases from `6/25` on. -/
theorem starOK_low {p₂ B β L₁ h : ℝ} (h2 : p₂ ≤ 1 / 3) (hB : p₂ < B * (1 - p₂)) (B2 : B ≤ 1 / 2) (β0 : 0 ≤ β) (hβ : B ≤ β ^ 2) (L2 : L₁ ≤ 1 / 2)
    (e0 : B * (1 + B) / 2 * β < h) (e1 : (1 + B * (1 - B) / 2) * (B * L₁) + B * (1 + B) / 2 * β * (1 - (1 + B) * L₁ / 2) < h) :
    ∀ δ > 0, ∃ η > 0, ∀ p, 6 / 25 ≤ p → p ≤ p₂ → StarOK p h L₁ δ η := by
  intro δ δ0
  set F0 := B * (1 + B) / 2 * β with hF0
  set F1 := (1 + B * (1 - B) / 2) * (B * L₁) + B * (1 + B) / 2 * β * (1 - (1 + B) * L₁ / 2) with hF1
  have q2 : 0 < 1 - p₂ := by linarith
  have b2 : p₂ / (1 - p₂) < B := by rwa [div_lt_iff₀ q2]
  obtain ⟨γ, γ0, g0, g1⟩ : ∃ γ > 0, F0 + γ ≤ h ∧ F1 + γ ≤ h := ⟨min (h - F0) (h - F1), lt_min (by linarith) (by linarith),
    by linarith [min_le_left (h - F0) (h - F1)], by linarith [min_le_right (h - F0) (h - F1)]⟩
  have r0 : 0 < B - p₂ / (1 - p₂) := by linarith
  refine ⟨min (δ * (B - p₂ / (1 - p₂)) / 2) (γ / 8), lt_min (by positivity) (by positivity), fun p p1 pp => ?_⟩
  generalize hη : min (δ * (B - p₂ / (1 - p₂)) / 2) (γ / 8) = η
  have η1 : η ≤ δ * (B - p₂ / (1 - p₂)) / 2 := hη ▸ min_le_left _ _
  have η2 : η ≤ γ / 8 := hη ▸ min_le_right _ _
  have η0 : 0 < η := hη ▸ lt_min (by positivity) (by positivity)
  intro L U hL hL1 U0 U1 hU
  have L' : 0 < L := by linarith
  have q : 0 < 1 - p := by linarith
  have hb : bb p = p / (1 - p) := rfl
  have b0 : 0 < bb p := by rw [hb]; exact div_pos (by linarith) q
  have bq : bb p * (1 - p) = p := by rw [hb]; field_simp
  have b3 : bb p ≤ p₂ / (1 - p₂) := by rw [hb, div_le_div_iff₀ q q2]; nlinarith
  have hU : U ≤ bb p * L + 2 * η := by
    have t : tgt p ≤ p := min_le_left _ _
    refine le_of_mul_le_mul_right ?_ q
    have : (bb p * L + 2 * η) * (1 - p) = p * L + 2 * η * (1 - p) := by rw [add_mul, mul_right_comm, bq]
    rw [this]; nlinarith
  unfold cC cD
  generalize p₂ / (1 - p₂) = b' at *
  generalize bb p = b at *
  have bB : b ≤ B := by linarith
  have ηδ : 2 * η ≤ (B - b) * L := by
    have : (B - b') * δ ≤ (B - b) * L := mul_le_mul (by linarith) hL δ0.le (by linarith)
    linarith
  have bL : b * L ≤ 1 / 2 * (1 / 2) := mul_le_mul (by linarith) (by linarith) L'.le (by norm_num)
  have UB : U ≤ B * L := by linarith
  have UB2 : B * L ≤ 1 / 4 := by have := mul_le_mul B2 (hL1.trans L2) L'.le (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
  have G0 : 0 ≤ 1 - (1 + b) * L / 2 := by linarith
  -- the square root
  have R : √((1 - L) * U * (1 - U) / L) ≤ β * (1 - (1 + b) * L / 2) := by
    exact root_le hβ β0 L' (by linarith) UB UB2 bB b0.le G0 (by linarith)
  have c1 : (1 + b * (1 - b) / 2) * U ≤ (1 + B * (1 - B) / 2) * (B * L) + 4 * η := by
    have a1 : 1 + b * (1 - b) / 2 ≤ 1 + B * (1 - B) / 2 := by nlinarith
    have a2 : 1 + B * (1 - B) / 2 ≤ 2 := by nlinarith
    calc _ ≤ (1 + B * (1 - B) / 2) * (B * L) := mul_le_mul a1 UB U0 (by nlinarith)
      _ ≤ _ := by linarith
  have c2 : b * (1 + b) / 2 * √((1 - L) * U * (1 - U) / L) ≤ B * (1 + B) / 2 * β * (1 - (1 + B) * L / 2) := by
    refine (mul_le_mul_of_nonneg_left R (by positivity)).trans ?_
    have k := cube_le (L := L) b0.le bB B2 (hL1.trans L2)
    have := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ β / 2)
    linarith
  -- linear in L
  have lin : (1 + B * (1 - B) / 2) * (B * L) + B * (1 + B) / 2 * β * (1 - (1 + B) * L / 2) ≤ max F0 F1 := by
    have f : ∀ x, (1 + B * (1 - B) / 2) * (B * x) + B * (1 + B) / 2 * β * (1 - (1 + B) * x / 2) =
        F0 + x * ((1 + B * (1 - B) / 2) * B - B * (1 + B) / 2 * β * ((1 + B) / 2)) := fun x => by rw [hF0]; ring
    have hF1' := hF1.trans (f L₁)
    rw [f L]
    generalize (1 + B * (1 - B) / 2) * B - B * (1 + B) / 2 * β * ((1 + B) / 2) = s at *
    rcases le_total 0 s with c | c
    · exact le_max_of_le_right (by rw [hF1']; gcongr)
    · exact le_max_of_le_left (by nlinarith)
  have : max F0 F1 ≤ h - γ := max_le (by linarith) (by linarith)
  linarith

/-- The source box: every signed sum at a bias in `[63 / 200, 1 / 3]` is nonnegative with probability at least `1/4`. -/
theorem source_low {b : ℝ} (h1 : 63 / 200 ≤ b) (h2 : b ≤ 1 / 3) (l : List ℝ) : 1 / 4 ≤ pr b l 0 := by
  have b0 : 0 ≤ b := by linarith
  have b1 : b ≤ 1 := by linarith
  rcases runsS00.good (C := scS00) (p := b) (t := 1 / 4) (L := 0) (s₁ := 1 / 1000) rfl (by norm_num [tabS00, SS]; linarith) (by norm_num [tabS00, SS]; linarith)
    (by linarith) (by linarith) (by norm_num [scS00]) (by norm_num [scS00]) topS00 searchS00 (.inr ⟨by norm_num [scS00], h2⟩) l with
    h | ⟨w, r, e, -, h⟩ | ⟨a, b', c, r, e, ha, hb, hc, h⟩
  · exact h.le
  · have := pr_one_ge b0 b1 w r
    rw [pr_perm b e]; nlinarith
  · -- three negative weights that outweigh the others
    rw [pr_perm b e]
    refine le_trans ?_ (pr_three_ge b0 b1 a b' c r)
    set H := a + b' + c with hH
    have H0 : H < 0 := by linarith
    have z0 : 0 < -(b * H) := by have := mul_pos_of_neg_of_neg (show -b < 0 by linarith) H0; linarith
    have ct := cantelli b0 b1 z0 r
    have H2 : 0 < H ^ 2 := by have := mul_pos_of_neg_of_neg H0 H0; linarith [sq H]
    have q0 : 0 ≤ b * (1 - b) := mul_nonneg b0 (by linarith)
    have lo : 99 / 100 ≤ pr b r (-(b * H)) := by
      refine le_trans ?_ ct
      have s := mul_le_mul_of_nonneg_left h q0
      rw [le_div_iff₀ (by have := mul_nonneg q0 (sq2_nonneg r); have := pow_pos z0 2; linarith)]
      have : b * (1 - b) * (1 / 1000 * H ^ 2) * 99 ≤ (b * H) ^ 2 := by
        have : b * (1 - b) * 99 ≤ 1000 * b ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have q : (2 / 3 : ℝ) ^ 3 ≤ (1 - b) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have := mul_le_mul q lo (by norm_num) (by positivity)
    norm_num at this; linarith

/-- **The inequality for biases just below `1/4`**, for lists: a probability close to `p` forces one weight that nearly decides the event. -/
theorem low_gap {δ : ℝ} (hδ : 0 < δ) : ∃ γ > 0, ∀ p : ℝ, 6 / 25 ≤ p → p ≤ 1 / 4 → ∀ l, pr p l 0 < p + γ →
    ∃ w r, l.Perm (w :: r) ∧ 1 - δ ≤ pr p r ((1 - p) * w) := by
  obtain ⟨η, η0, zone⟩ := starOK_low (p₂ := 1 / 4) (B := 33334 / 100000) (β := 57736 / 100000) (L₁ := 4272 / 10000) (h := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) δ hδ
  refine ⟨min η (1 / 10 ^ 9), lt_min η0 (by norm_num), fun p p1 p2 l hl => ?_⟩
  have g1 := min_le_left η (1 / 10 ^ 9)
  have g2 : min η (1 / 10 ^ 9) ≤ 1 / 1000000000 := (min_le_right _ _).trans (by norm_num)
  have t : tgt p = p := by
    have : (3 / 4 : ℝ) ^ 3 ≤ (1 - p) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    exact min_eq_left (by norm_num at this; linarith)
  rcases good_low runsC00 (C := scC00) (p := p) (t := 25000001 / 100000000) (L := 4272 / 10000) (s₁ := -1) rfl (by norm_num [tabC00, SS]; linarith)
    (by norm_num [tabC00, SS]; linarith) p1 (by linarith) (by norm_num [scC00]) (by norm_num [scC00]) topC00 searchC00 (.inl rfl) l with
    h | ⟨w, r, e, w0, h⟩ | ⟨a, b, c, r, -, a0, b0, c0, h⟩
  · linarith
  · refine ⟨w, r, e, ?_⟩
    rw [pr_perm p e] at hl
    have p0 : 0 < p := by linarith
    have q0 : 0 < 1 - p := by linarith
    obtain ⟨hb, b0, b1⟩ := bb_facts p0.le (by linarith)
    have src : ∀ l, 1 / 4 ≤ pr (bb p) l 0 := source_low (by nlinarith) (by nlinarith)
    by_contra hc
    push Not at hc
    have hL : ex p (ind (Set.Iio (-((1 - p) * w)))) r 0 = 1 - pr p r ((1 - p) * w) := by rw [ex_Iio, zero_sub, neg_neg]
    have hU : ex p (ind (Set.Ici (p * w))) r 0 = pr p r (-(p * w)) := by rw [pr_eq_ind, zero_sub]
    have total : pr p (w :: r) 0 = (1 - p) * pr p r (-(p * w)) + p * pr p r ((1 - p) * w) := by rw [pr_cons, zero_sub, zero_add]
    have lt := zone p p1 p2 (1 - pr p r ((1 - p) * w)) (pr p r (-(p * w))) (by linarith) (by linarith) (pr_nonneg p0.le (by linarith) r _)
      (pr_le_one p0.le (by linarith) r _) (by rw [t]; linarith)
    refine absurd (tails part1 p0 (by linarith) r ?_ hL hU (by linarith) fun x hx acc _ => ?_) (not_le.2 lt)
    · have := mul_pos q0 w0; have := mul_pos p0 w0; linarith
    · refine (src acc).trans (pr_mono b0 b1 acc ?_)
      have h1 := mul_le_mul_of_nonneg_left hx.le b0
      have h2 : bb p * -((1 - p) * w) = -(p * w) := by linear_combination (-w) * hb
      rw [h2] at h1; linarith
  · have := sq2_nonneg r
    have : 0 < (a + b + c) ^ 2 := by have n : a + b + c < 0 := by linarith
                                     nlinarith [mul_pos_of_neg_of_neg n n]
    linarith

end KSums
