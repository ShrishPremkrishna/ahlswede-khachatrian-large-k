import AK.Gap
import KSums.TableSound

/-!
# The claimed minimum on a box

On each side of `2/5` one of the two probabilities increases with the bias and the other decreases. So the least of them is on the whole box at most the larger
of their values at any one split point `x`, and at least the smaller of their values at the two ends. Both are tested in integers over `2 ^ 200`.
-/

namespace AK

open Finset Real KSums

/-- The increasing and the decreasing probability, over `SS ^ 5`. -/
def upN (m x : ℕ) : ℕ := bif Nat.beq m 0 then (3 * (x * x) * (SS - x) + x * x * x) * (SS * SS) else 10 * (x * x * x) * ((SS - x) * (SS - x)) + 5 * (x * x * x * x) * (SS - x) + x * x * x * x * x
@[inherit_doc upN] def dnN (m x : ℕ) : ℕ := bif Nat.beq m 0 then (SS - x) * (SS - x) * (SS - x) * (SS - x) * (SS - x) + 5 * x * ((SS - x) * (SS - x) * (SS - x) * (SS - x)) else (SS - x) * (SS - x) * (SS * SS * SS)

/-- The same as functions of the bias. -/
noncomputable def upR (m : ℕ) (p : ℝ) : ℝ := if m = 0 then kT.prob p else kP.prob p
@[inherit_doc upR] noncomputable def dnR (m : ℕ) (p : ℝ) : ℝ := if m = 0 then kM.prob p else kZ.prob p

/-- `N / SS ^ 5` with room `2 / SS` is below the target `T`. -/
def below (T N : ℕ) : Bool := Nat.ble ((N + 2 * (SS * SS * SS * SS)) * 65536) ((T + 1) * (SS * SS * SS * SS * SS))

/-- The target `T` is above the claimed minimum on the box, by the split point `x`; `m` is the side of `2/5`. -/
def tgtOK (m p₁ p₂ T x : ℕ) : Bool :=
  bif Nat.beq m 1 then Nat.ble ((44 * SS + 2 * 125) * 65536) (125 * (T + 1) * SS)
  else Nat.ble x SS && Nat.ble p₂ SS && (bif Nat.ble p₂ x then below T (upN m p₂) else bif Nat.ble x p₁ then below T (dnN m p₁) else below T (upN m x) && below T (dnN m x))

/-- `g₀` is below the claimed minimum on the box. -/
def lowOK (m p₁ p₂ g₀ : ℕ) : Bool :=
  bif Nat.beq m 1 then Nat.ble (125 * g₀) (44 * 65536)
  else Nat.ble p₂ SS && Nat.ble p₁ SS && Nat.ble (g₀ * (SS * SS * SS * SS * SS)) (65536 * upN m p₁) && Nat.ble (g₀ * (SS * SS * SS * SS * SS)) (65536 * dnN m p₂)

/-! ### Monotone probabilities -/

lemma mono_T {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : kT.prob x ≤ kT.prob y := by
  rw [prob_T, prob_T]
  have e : 3 * y ^ 2 * (1 - y) + y ^ 3 - (3 * x ^ 2 * (1 - x) + x ^ 3) = (y - x) * (3 * (x + y) - 2 * (x ^ 2 + x * y + y ^ 2)) := by ring
  have : 0 ≤ (y - x) * (3 * (x + y) - 2 * (x ^ 2 + x * y + y ^ 2)) := mul_nonneg (by linarith) (by nlinarith)
  linarith

lemma mono_Z {x y : ℝ} (h : x ≤ y) (h1 : y ≤ 1) : kZ.prob y ≤ kZ.prob x := by
  rw [prob_Z, prob_Z]; nlinarith

lemma mono_M {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : kM.prob y ≤ kM.prob x := by
  have D : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (1 - t) ^ 5 + 5 * t * (1 - t) ^ 4) (-(20 * t * (1 - t) ^ 3)) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    exact ((a.pow 5).add (((hasDerivAt_id t).const_mul 5).mul (a.pow 4))).congr_deriv (by simp; ring)
  have := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [interior_Icc] at ht; rw [(D t).deriv]; have := mul_nonneg ht.1.le (pow_nonneg (sub_nonneg.2 ht.2.le) 3); linarith)
  rw [prob_M, prob_M]
  exact this ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h

lemma mono_P {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : kP.prob x ≤ kP.prob y := by
  have D : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 10 * t ^ 3 * (1 - t) ^ 2 + 5 * t ^ 4 * (1 - t) + t ^ 5) (30 * t ^ 2 * (1 - t) ^ 2) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    have b := hasDerivAt_id t
    exact ((((b.pow 3).const_mul 10).mul (a.pow 2)).add (((b.pow 4).const_mul 5).mul a) |>.add (b.pow 5)).congr_deriv (by simp; ring) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [mul_assoc])
  have := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) (fun t _ => (D t).continuousAt.continuousWithinAt) (fun t _ => (D t).differentiableAt.differentiableWithinAt)
    (fun t _ => by rw [(D t).deriv]; positivity)
  rw [prob_P, prob_P]
  exact this ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h

lemma up_mono (m : ℕ) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : upR m x ≤ upR m y := by
  unfold upR; split_ifs; exacts [mono_T h0 h h1, mono_P h0 h h1]

lemma dn_mono (m : ℕ) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : dnR m y ≤ dnR m x := by
  unfold dnR; split_ifs; exacts [mono_M h0 h h1, mono_Z h h1]

/-! ### Integers -/

lemma upN_eq {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) (m : ℕ) {x : ℕ} (hx : x ≤ SS) : (upN m x : ℝ) = upR m (x / S) * (S * S * S * S * S) := by
  have e : ((SS - x : ℕ) : ℝ) = S - x := by rw [Nat.cast_sub hx, ← eS]
  unfold upN upR
  rw [bif_beq]
  split_ifs
  · rw [prob_T]
    generalize SS - x = y at e ⊢
    generalize SS = N at eS ⊢
    push_cast; rw [e, ← eS]; field_simp
  · rw [prob_P]
    generalize SS - x = y at e ⊢
    push_cast; rw [e]; field_simp

lemma dnN_eq {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) (m : ℕ) {x : ℕ} (hx : x ≤ SS) : (dnN m x : ℝ) = dnR m (x / S) * (S * S * S * S * S) := by
  have e : ((SS - x : ℕ) : ℝ) = S - x := by rw [Nat.cast_sub hx, ← eS]
  unfold dnN dnR
  rw [bif_beq]
  split_ifs
  · rw [prob_M]
    generalize SS - x = y at e ⊢
    push_cast; rw [e]; field_simp
  · rw [prob_Z]
    generalize SS - x = y at e ⊢
    generalize SS = N at eS ⊢
    push_cast; rw [e, ← eS]; field_simp

lemma below_ok {S v : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) {T N : ℕ} (h : below T N = true) (hv : (N : ℝ) = v * (S * S * S * S * S)) : (v + 2 / S) * 65536 ≤ T + 1 := by
  unfold below at h
  rw [ble_iff] at h
  have h : ((N : ℝ) + 2 * (S * S * S * S)) * 65536 ≤ (T + 1) * (S * S * S * S * S) := by rw [eS]; generalize SS = N' at h ⊢; exact_mod_cast h
  rw [hv] at h
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S * S * S * S * S)
  calc (v + 2 / S) * 65536 * (S * S * S * S * S) = (v * (S * S * S * S * S) + 2 * (S * S * S * S)) * 65536 := by field_simp
    _ ≤ _ := h

/-- The least probability by the side of `2/5`. -/
lemma low_eq {m : ℕ} {p : ℝ} (hm : m = 0 ∨ m = 2) (h0 : m = 0 → p < 2 / 5) (h2 : m = 2 → 2 / 5 < p) : low p = min (upR m p) (dnR m p) := by
  unfold low upR dnR
  rcases hm with rfl | rfl
  · rw [ite_eq_left (h0 rfl)]; simp
  · have := h2 rfl
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp

lemma low_half {p : ℝ} (h : p = 2 / 5) : low p = 44 / 125 := by
  unfold low; rw [ite_eq_right (by linarith), ite_eq_left h, prob_T, h]; norm_num

/-- **The target.** -/
theorem tgt_ok {S p : ℝ} {m p₁ p₂ T x : ℕ} (hb : Bias p₁ p₂ p S) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hm : m ≤ 2) (h0 : m = 0 → p < 2 / 5) (h1 : m = 1 → p = 2 / 5) (h2 : m = 2 → 2 / 5 < p)
    (h : tgtOK m p₁ p₂ T x = true) : (low p + 2 / S) * 65536 ≤ T + 1 := by
  have S0 := hb.S0
  have eS := hb.eS
  unfold tgtOK at h
  rw [bif_beq] at h
  split_ifs at h with e
  · rw [low_half (h1 e)]
    rw [ble_iff] at h
    have h : ((44 : ℝ) * S + 2 * 125) * 65536 ≤ 125 * (T + 1) * S := by rw [eS]; generalize SS = N' at h ⊢; exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 125 * S)
    calc ((44 : ℝ) / 125 + 2 / S) * 65536 * (125 * S) = (44 * S + 2 * 125) * 65536 := by field_simp
      _ ≤ _ := h
      _ = _ := by ring
  · rw [low_eq (by omega) h0 h2]
    simp only [Bool.and_eq_true, ble_iff, bif_ble] at h
    obtain ⟨⟨xS, pS⟩, h⟩ := h
    have q1 : (p₁ : ℝ) / S ≤ p := by rw [div_le_iff₀ S0]; exact hb.lo
    have q2 : p ≤ (p₂ : ℝ) / S := by rw [le_div_iff₀ S0]; exact hb.hi
    have p12 : p₁ ≤ p₂ := Nat.cast_le (α := ℝ).1 (hb.lo.trans hb.hi)
    have one : ∀ {y : ℕ}, y ≤ SS → (y : ℝ) / S ≤ 1 := fun {y} hy => by rw [div_le_one S0, eS]; exact Nat.cast_le.2 hy
    have nn : ∀ y : ℕ, 0 ≤ (y : ℝ) / S := fun y => by positivity
    split_ifs at h with c1 c2
    · have := below_ok S0 eS h (upN_eq S0 eS m pS)
      have := up_mono m hp q2 (one pS)
      have := min_le_left (upR m p) (dnR m p)
      linarith
    · have := below_ok S0 eS h (dnN_eq S0 eS m (p12.trans pS))
      have := dn_mono m (nn p₁) q1 hp1
      have := min_le_right (upR m p) (dnR m p)
      linarith
    · rw [Bool.and_eq_true] at h
      rcases le_total p (x / S) with c | c
      · have := below_ok S0 eS h.1 (upN_eq S0 eS m xS)
        have := up_mono m hp c (one xS)
        have := min_le_left (upR m p) (dnR m p)
        linarith
      · have := below_ok S0 eS h.2 (dnN_eq S0 eS m xS)
        have := dn_mono m (nn x) c hp1
        have := min_le_right (upR m p) (dnR m p)
        linarith

/-- **The number `g₀`.** -/
theorem low_ok {S p : ℝ} {m p₁ p₂ g₀ : ℕ} (hb : Bias p₁ p₂ p S) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hm : m ≤ 2) (h0 : m = 0 → p < 2 / 5) (h1 : m = 1 → p = 2 / 5) (h2 : m = 2 → 2 / 5 < p)
    (h : lowOK m p₁ p₂ g₀ = true) : (g₀ : ℝ) / 65536 ≤ low p := by
  have S0 := hb.S0
  have eS := hb.eS
  unfold lowOK at h
  rw [bif_beq] at h
  split_ifs at h with e
  · rw [low_half (h1 e)]
    rw [ble_iff] at h
    have h : (125 : ℝ) * g₀ ≤ 44 * 65536 := by exact_mod_cast h
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  · rw [low_eq (by omega) h0 h2]
    simp only [Bool.and_eq_true, ble_iff] at h
    obtain ⟨⟨⟨pS, pS'⟩, k1⟩, k2⟩ := h
    have q1 : (p₁ : ℝ) / S ≤ p := by rw [div_le_iff₀ S0]; exact hb.lo
    have q2 : p ≤ (p₂ : ℝ) / S := by rw [le_div_iff₀ S0]; exact hb.hi
    have V : 0 < S * S * S * S * S := by positivity
    have g : ∀ {N : ℕ} {v : ℝ}, g₀ * (SS * SS * SS * SS * SS) ≤ 65536 * N → (N : ℝ) = v * (S * S * S * S * S) → (g₀ : ℝ) / 65536 ≤ v := fun {N v} h e => by
      have h : (g₀ : ℝ) * (S * S * S * S * S) ≤ 65536 * N := by rw [eS]; generalize SS = N' at h ⊢; exact_mod_cast h
      rw [e] at h
      rw [div_le_iff₀ (by norm_num)]
      refine le_of_mul_le_mul_right ?_ V
      linarith
    have a := g k1 (upN_eq S0 eS m pS')
    have b := g k2 (dnN_eq S0 eS m pS)
    refine le_min (a.trans (up_mono m (by positivity) q1 hp1)) (b.trans (dn_mono m hp q2 ?_))
    rw [div_le_one S0, eS]; exact Nat.cast_le.2 pS

end AK
