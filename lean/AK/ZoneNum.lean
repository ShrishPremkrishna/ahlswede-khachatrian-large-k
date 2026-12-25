import AK.Find
import AK.Interface
import KSums.SearchSound

/-!
# The condition of the zone lemma in integers

`zoneI` checks `ZoneOK` for all biases of a box at once: every quantity is replaced by its worse bound.
-/

namespace AK

open Real KSums

/-- The condition from bounds: `b₁ ≤ b`, `b (1 - b) ≤ B`, `b (1 + b) / 2 ≤ D`, the ratio at most `ρ'`, with root at most `r`, and the variance term at most `X`. -/
lemma zone_real {p κ θ lam s ρ b₁ B D ρ' r X m : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (θ0 : 0 < θ) (l0 : 0 ≤ lam) (s0 : 0 ≤ s) (h1 : b₁ ≤ bb p) (hB : bb p * (1 - bb p) ≤ B)
    (hD : cD p ≤ D) (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') (hr : ρ' ≤ r ^ 2) (r0 : 0 ≤ r) (hX : p * (1 - p) * s ≤ X) (hm : m ≤ b₁ * θ - lam) (m0 : 0 < m)
    (h : (1 + B / 2) * (ρ' * (X / (X + θ ^ 2))) + D * r + κ ≤ m ^ 2 / (m ^ 2 + s * B)) : ZoneOK p κ θ lam s ρ := by
  have q0 : 0 < 1 - p := by linarith
  have b0 : 0 < bb p := div_pos hp0 q0
  have b1 : bb p ≤ 1 := by rw [bb, div_le_one q0]; linarith
  have bB0 : 0 ≤ bb p * (1 - bb p) := mul_nonneg b0.le (by linarith)
  have mb : m ≤ bb p * θ - lam := hm.trans (by gcongr)
  have x0 : 0 ≤ p * (1 - p) * s := mul_nonneg (mul_nonneg hp0.le q0.le) s0
  refine ⟨θ0, s0, by linarith, by linarith, ?_⟩
  have u : p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2) ≤ X / (X + θ ^ 2) := by
    have t0 : 0 < θ ^ 2 := pow_pos θ0 2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (sq_nonneg θ)]
  have c1 : cC p ≤ 1 + B / 2 := by unfold cC; linarith
  have c0 : 0 ≤ cC p := by unfold cC; linarith
  have d0 : 0 ≤ cD p := by unfold cD; positivity
  have a1 : cC p * (ρ * (p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2))) ≤ (1 + B / 2) * (ρ' * (X / (X + θ ^ 2))) := by
    have : 0 ≤ p * (1 - p) * s / (p * (1 - p) * s + θ ^ 2) := by positivity
    have := ρ0.trans hρ
    have : 0 ≤ 1 + B / 2 := by linarith
    gcongr
  have a2 : cD p * √ρ ≤ D * r := by
    have : √ρ ≤ r := Real.sqrt_le_iff.2 ⟨r0, hρ.trans hr⟩
    have := d0.trans hD
    gcongr
  have B0 := bB0.trans hB
  have a3 : m ^ 2 / (m ^ 2 + s * B) ≤ (bb p * θ - lam) ^ 2 / ((bb p * θ - lam) ^ 2 + s * (bb p * (1 - bb p))) := by
    have m2 : m ^ 2 ≤ (bb p * θ - lam) ^ 2 := by gcongr
    have : 0 < (bb p * θ - lam) ^ 2 := lt_of_lt_of_le (by positivity) m2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : s * (bb p * (1 - bb p)) ≤ s * B := by gcongr
    have k2 : 0 ≤ s * (bb p * (1 - bb p)) := by positivity
    nlinarith [mul_le_mul m2 k1 k2 (by positivity)]
  linarith

/-- `x / y` rounded up. -/
lemma cdiv_real (x : ℕ) {y : ℕ} (hy : 0 < y) : (x : ℝ) / y ≤ ((x / y + 1 : ℕ) : ℝ) := by
  have y0 : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ y0]
  have := (Nat.lt_div_mul_add (a := x) hy).le
  have e : (x / y + 1) * y = x / y * y + y := by ring
  exact_mod_cast this.trans e.ge

lemma fdiv_real (x y : ℕ) : ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := Nat.cast_div_le

set_option maxHeartbeats 1000000 in
/-- **`zoneI` gives `ZoneOK`** with room `1 / S`. The ratio is `W / W'` with `W ≤ w` and `w' ≤ W'` up to a common factor `F`. -/
theorem zoneI_ok {p₁ p₂ θ lam s w w' r : ℕ} (h : zoneI p₁ p₂ θ lam s w w' r = true) (θ0 : 0 < θ) {p S : ℝ} (hb : Bias p₁ p₂ p S) (hp : 0 < p) {W W' F : ℝ}
    (F0 : 0 < F) (W0 : 0 ≤ W) (hW : W * F ≤ w) (hW' : (w' : ℝ) ≤ W' * F) : ZoneOK p (1 / S) (θ / S) (lam / S) (s / S) (W / W') := by
  obtain ⟨S0, -, eS, lo, hi, one⟩ := hb
  unfold zoneI at h
  simp only [frc_eq] at h
  have SS0 : 0 < SS := by norm_num [SS]
  have even : SS / 4 * 4 = SS := by norm_num [SS]
  generalize SS = N at h eS one SS0 even
  subst eS
  obtain ⟨b₁, eb1⟩ : ∃ y, y = p₁ * N / (N - p₁) := ⟨_, rfl⟩
  rw [← eb1] at h
  obtain ⟨b₂, eb2⟩ : ∃ y, y = p₂ * N / (N - p₂) + 1 := ⟨_, rfl⟩
  rw [← eb2] at h
  simp only [frc_eq] at h
  obtain ⟨m, em⟩ : ∃ y, y = b₁ * θ / N - lam := ⟨_, rfl⟩
  rw [← em] at h
  obtain ⟨B, eB⟩ : ∃ y, y = (bif Nat.ble N (2 * b₁) then b₁ * (N - b₁) / N + 1 else N / 4) := ⟨_, rfl⟩
  rw [← eB] at h
  obtain ⟨ρ, eρ⟩ : ∃ y, y = w * N / w' + 1 := ⟨_, rfl⟩
  rw [← eρ] at h
  simp only [frc_eq] at h
  obtain ⟨X, eX⟩ : ∃ y, y = p₂ * (N - p₂) * s / (N * N) + 1 := ⟨_, rfl⟩
  rw [← eX] at h
  simp only [frc_eq] at h
  obtain ⟨t, et⟩ : ∃ y, y = θ * θ / N := ⟨_, rfl⟩
  rw [← et] at h
  obtain ⟨u, eu⟩ : ∃ y, y = X * N / (X + t) + 1 := ⟨_, rfl⟩
  rw [← eu] at h
  simp only [frc_eq] at h
  obtain ⟨mm, emm⟩ : ∃ y, y = m * m / N := ⟨_, rfl⟩
  rw [← emm] at h
  obtain ⟨D, eD⟩ : ∃ y, y = b₂ * (N + b₂) / (2 * N) + 1 := ⟨_, rfl⟩
  rw [← eD] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩, h7⟩ := h
  have h1 := blt_lt h1
  have h2 := blt_lt h2
  have h3 := Nat.le_of_ble_eq_true h3
  have h4 := Nat.le_of_ble_eq_true h4
  have h6 := blt_lt h6
  have h7 := Nat.le_of_ble_eq_true h7
  have half : p ≤ 1 / 2 := by
    have : (2 * p₂ : ℝ) ≤ N := by exact_mod_cast h3
    refine le_of_mul_le_mul_right ?_ S0; linarith
  have q0 : 0 < 1 - p := by linarith
  have p12 : p₁ ≤ p₂ := by exact_mod_cast lo.trans hi
  have two : 2 * p₂ ≤ N := h3
  have r1 : ((N - p₁ : ℕ) : ℝ) = N - p₁ := by rw [Nat.cast_sub (by omega)]
  have r2 : ((N - p₂ : ℕ) : ℝ) = N - p₂ := by rw [Nat.cast_sub (by omega)]
  have n1 : (0 : ℝ) < N - p₁ := by rw [← r1]; exact_mod_cast (by omega : 0 < N - p₁)
  have n2 : (0 : ℝ) < N - p₂ := by rw [← r2]; exact_mod_cast (by omega : 0 < N - p₂)
  -- the transformed bias
  have hb1 : (b₁ : ℝ) / N ≤ bb p := by
    have k := fdiv_real (p₁ * N) (N - p₁)
    rw [← eb1, r1, Nat.cast_mul] at k
    rw [bb, div_le_iff₀ S0]
    refine k.trans ?_
    rw [div_le_iff₀ n1, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ q0]
    nlinarith
  have hb2 : bb p ≤ (b₂ : ℝ) / N := by
    have k := cdiv_real (p₂ * N) (y := N - p₂) (by omega)
    rw [← eb2, r2, Nat.cast_mul] at k
    rw [bb, le_div_iff₀ S0]
    refine le_trans ?_ k
    rw [le_div_iff₀ n2, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ q0]
    nlinarith
  have b0 : 0 < bb p := div_pos hp q0
  have hB : bb p * (1 - bb p) ≤ (B : ℝ) / N := by
    rw [eB, bif_ble]
    split_ifs with c
    · have c' : (N : ℝ) ≤ 2 * b₁ := by exact_mod_cast c
      have b1N : (b₁ : ℝ) ≤ N := by
        have : bb p ≤ 1 := by rw [bb, div_le_one q0]; linarith
        have := hb1.trans this; rwa [div_le_one S0] at this
      have k := cdiv_real (b₁ * (N - b₁)) SS0
      rw [Nat.cast_mul, Nat.cast_sub (by exact_mod_cast b1N)] at k
      have e : bb p * (1 - bb p) ≤ (b₁ : ℝ) / N * (1 - b₁ / N) := by
        have : 1 / 2 ≤ (b₁ : ℝ) / N := by rw [le_div_iff₀ S0]; linarith
        nlinarith
      refine e.trans ?_
      rw [le_div_iff₀ S0]
      refine le_trans (le_of_eq ?_) k
      field_simp
    · have k : ((N / 4 : ℕ) : ℝ) * 4 = N := by exact_mod_cast even
      rw [le_div_iff₀ S0]
      nlinarith [sq_nonneg (2 * bb p - 1)]
  have hD : cD p ≤ (D : ℝ) / N := by
    have k := cdiv_real (b₂ * (N + b₂)) (y := 2 * N) (by omega)
    rw [← eD] at k
    rw [le_div_iff₀ S0]
    refine le_trans ?_ k
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    have : bb p * (1 + bb p) ≤ (b₂ : ℝ) / N * (1 + b₂ / N) := by gcongr
    calc cD p * N * (2 * N) = bb p * (1 + bb p) * (N * N) := by unfold cD; ring
      _ ≤ (b₂ : ℝ) / N * (1 + b₂ / N) * (N * N) := by gcongr
      _ = _ := by field_simp
  have w0 : (0 : ℝ) < w' := by exact_mod_cast h2
  have W'0 : 0 < W' := pos_of_mul_pos_left (w0.trans_le hW') F0.le
  have hρ : W / W' ≤ (ρ : ℝ) / N := by
    have k := cdiv_real (w * N) h2
    rw [← eρ] at k
    rw [le_div_iff₀ S0]
    refine le_trans ?_ k
    rw [Nat.cast_mul, div_mul_eq_mul_div, div_le_div_iff₀ W'0 w0]
    refine le_of_mul_le_mul_right ?_ F0
    calc W * N * w' * F = W * F * N * w' := by ring
      _ ≤ w * N * (W' * F) := by gcongr
      _ = _ := by ring
  have hr : (ρ : ℝ) / N ≤ ((r : ℝ) / N) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ S0 (by positivity)]
    have : (ρ : ℝ) * N ≤ r * r := by exact_mod_cast h4
    nlinarith
  have hX : p * (1 - p) * (s / N) ≤ (X : ℝ) / N := by
    have k := cdiv_real (p₂ * (N - p₂) * s) (y := N * N) (by positivity)
    rw [← eX, Nat.cast_mul, Nat.cast_mul, r2, Nat.cast_mul] at k
    rw [le_div_iff₀ S0]
    refine le_trans ?_ k
    rw [le_div_iff₀ (by positivity)]
    have two' : (2 : ℝ) * p₂ ≤ N := by exact_mod_cast two
    have : p * N * (N - p * N) ≤ p₂ * (N - p₂) := by nlinarith
    calc p * (1 - p) * (s / N) * N * (N * N) = p * N * (N - p * N) * s := by field_simp
      _ ≤ _ := by gcongr
  have hm : (m : ℝ) / N ≤ (b₁ : ℝ) / N * (θ / N) - lam / N := by
    have k := fdiv_real (b₁ * θ) N
    have e : (m : ℝ) + lam = ((b₁ * θ / N : ℕ) : ℝ) := by exact_mod_cast (by omega : m + lam = b₁ * θ / N)
    rw [Nat.cast_mul] at k
    rw [div_mul_div_comm, ← div_div, ← sub_div]
    gcongr; linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast h1
  have mm0 : (0 : ℝ) < mm := by exact_mod_cast h6
  refine zone_real hp half (by have : (0 : ℝ) < θ := by exact_mod_cast θ0
                               positivity) (by positivity) (by positivity) hb1 hB hD (div_nonneg W0 W'0.le) hρ hr (by positivity) hX hm (by positivity) ?_
  have xn : 0 < X := by rw [eX]; exact Nat.succ_pos _
  have x0 : (0 : ℝ) < X := by exact_mod_cast xn
  have hu : (X : ℝ) / N / (X / N + (θ / N) ^ 2) ≤ (u : ℝ) / N := by
    have k := cdiv_real (X * N) (y := X + t) (by omega)
    have k2 := fdiv_real (θ * θ) N
    rw [← et] at k2
    rw [← eu] at k
    push_cast at k k2
    have e : (X : ℝ) / N / (X / N + (θ / N) ^ 2) = X / (X + θ * θ / N) := by field_simp
    rw [e, le_div_iff₀ S0]
    refine le_trans ?_ k
    rw [div_mul_eq_mul_div]; gcongr
  have hK : ((mm * N / (mm + (s * B / N + 1)) : ℕ) : ℝ) / N ≤ ((m : ℝ) / N) ^ 2 / ((m / N) ^ 2 + s / N * (B / N)) := by
    have k := fdiv_real (mm * N) (mm + (s * B / N + 1))
    have k1 := cdiv_real (s * B) SS0
    have k2 := fdiv_real (m * m) N
    rw [← emm] at k2
    push_cast at k k1 k2
    have e : ((m : ℝ) / N) ^ 2 / ((m / N) ^ 2 + s / N * (B / N)) = m * m / N / (m * m / N + s * B / N) := by field_simp
    rw [e, div_le_iff₀ S0]
    refine k.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have z0 : (0 : ℝ) ≤ s * B / N := by positivity
    have : (mm : ℝ) * (s * B / N) ≤ m * m / N * (((s * B / N : ℕ) : ℝ) + 1) := by gcongr
    nlinarith
  refine le_trans ?_ hK
  have hC : 1 + (B : ℝ) / N / 2 ≤ ((N + (B / 2 + 1) : ℕ) : ℝ) / N := by
    have k := cdiv_real B (y := 2) (by norm_num)
    rw [le_div_iff₀ S0]; push_cast at k ⊢
    have : (1 + (B : ℝ) / N / 2) * N = N + B / 2 := by field_simp
    linarith
  have key : ((N + (B / 2 + 1) : ℕ) : ℝ) * ρ * u + D * r * N + N * N ≤ ((mm * N / (mm + (s * B / N + 1)) : ℕ) : ℝ) * (N * N) := by exact_mod_cast h7
  calc (1 + (B : ℝ) / N / 2) * ((ρ : ℝ) / N * ((X : ℝ) / N / (X / N + (θ / N) ^ 2))) + (D : ℝ) / N * (r / N) + 1 / N
      ≤ ((N + (B / 2 + 1) : ℕ) : ℝ) / N * ((ρ : ℝ) / N * ((u : ℝ) / N)) + (D : ℝ) / N * (r / N) + 1 / N := by gcongr
    _ = (((N + (B / 2 + 1) : ℕ) : ℝ) * ρ * u + D * r * N + N * N) / (N * N * N) := by field_simp
    _ ≤ (((mm * N / (mm + (s * B / N + 1)) : ℕ) : ℝ) * (N * N)) / (N * N * N) := by gcongr
    _ = _ := by field_simp

end AK
