import AK.ZoneSum

/-!
# Offsets of the patterns in a zone leaf

`thOK` and `laOK` give the bounds of the offsets, for every bias of the box and all sizes in their intervals.
-/

namespace AK

open Finset Real KSums

variable {p S : ℝ} {p₁ p₂ j : ℕ} {s : Bool} {w : Fin j → WI} {a : Fin j → ℝ} {x y : Fin j → ℕ}

lemma lo_sum (hw : ∀ i, 0 ≤ a i ∧ ((w i).lo : ℝ) ≤ a i * S ∧ a i * S ≤ (w i).hi) (A : Finset (Fin j)) : ((∑ i ∈ A, (w i).lo : ℕ) : ℝ) ≤ (∑ i ∈ A, a i) * S := by
  rw [Nat.cast_sum, sum_mul]; exact sum_le_sum fun i _ => (hw i).2.1

lemma hi_sum (hw : ∀ i, 0 ≤ a i ∧ ((w i).lo : ℝ) ≤ a i * S ∧ a i * S ≤ (w i).hi) (A : Finset (Fin j)) : (∑ i ∈ A, a i) * S ≤ ((∑ i ∈ A, (w i).hi : ℕ) : ℝ) := by
  rw [Nat.cast_sum, sum_mul]; exact sum_le_sum fun i _ => (hw i).2.2

lemma sg_neg (hs : ∀ i, (w i).s = false) (B : Finset (Fin j)) : ∑ i ∈ B, sg (w i) (a i) = -∑ i ∈ B, a i := by
  rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by simp [sg, hs i]

lemma sg_pos (hs : ∀ i, (w i).s = true) (B : Finset (Fin j)) : ∑ i ∈ B, sg (w i) (a i) = ∑ i ∈ B, a i :=
  sum_congr rfl fun i _ => by simp [sg, hs i]

/-- The two conditions as inequalities of real numbers. -/
lemma thOK_neg {θ a b : ℕ} (eS : S = (SS : ℕ)) (h : thOK false p₁ p₂ θ a b = true) : (a : ℝ) * S + θ * (a + b) ≤ p₁ * (a + b) := by
  rw [eS]; unfold thOK at h; rw [Bool.cond_false, ble_iff] at h
  generalize SS = N at h ⊢; exact_mod_cast h

@[inherit_doc thOK_neg] lemma thOK_pos {θ a b : ℕ} (eS : S = (SS : ℕ)) (h : thOK true p₁ p₂ θ a b = true) : ((θ : ℝ) + p₂) * (a + b) ≤ a * S := by
  rw [eS]; unfold thOK at h; rw [Bool.cond_true, ble_iff] at h
  generalize SS = N at h ⊢; exact_mod_cast h

@[inherit_doc thOK_neg] lemma laOK_neg {lam a b : ℕ} (eS : S = (SS : ℕ)) (h : laOK false p₁ p₂ lam a b = true) : (a : ℝ) * S ≤ (p₁ + lam) * (a + b) := by
  rw [eS]; unfold laOK at h; rw [Bool.cond_false, ble_iff] at h
  generalize SS = N at h ⊢; exact_mod_cast h

@[inherit_doc thOK_neg] lemma laOK_pos {lam a b : ℕ} (eS : S = (SS : ℕ)) (h : laOK true p₁ p₂ lam a b = true) : (p₂ : ℝ) * (a + b) ≤ a * S + lam * (a + b) := by
  rw [eS]; unfold laOK at h; rw [Bool.cond_true, ble_iff] at h
  generalize SS = N at h ⊢; exact_mod_cast h

lemma th_ok (hb : Bias p₁ p₂ p S) (hw : ∀ i, 0 ≤ a i ∧ ((w i).lo : ℝ) ≤ a i * S ∧ a i * S ≤ (w i).hi) (hs : ∀ i, (w i).s = s)
    (hx : ∀ i, x i = bif s then (w i).lo else (w i).hi) (hy : ∀ i, y i = bif s then (w i).hi else (w i).lo) {θ : ℕ}
    (hθ : (bif s then Nat.ble (θ + p₂) SS else Nat.ble θ p₁) = true) {A : Finset (Fin j)} (h : thOK s p₁ p₂ θ (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i) = true) :
    θ / S * ∑ i, a i ≤ off p (fun i => sg (w i) (a i)) A := by
  have S0 := hb.S0
  have eS := hb.eS
  have q1 : (p₁ : ℝ) ≤ S := by rw [eS]; exact_mod_cast (Nat.cast_le (α := ℝ).1 (hb.lo.trans hb.hi)).trans hb.one
  have a0 : ∀ A : Finset (Fin j), 0 ≤ ∑ i ∈ A, a i := fun A => sum_nonneg fun i _ => (hw i).1
  have t0 : (0 : ℝ) ≤ θ := Nat.cast_nonneg _
  rw [off_split, ← sum_add_sum_compl A a]
  cases s
  · rw [sg_neg hs, sg_neg hs]
    have ex : ∑ i ∈ A, x i = ∑ i ∈ A, (w i).hi := sum_congr rfl fun i _ => hx i
    have ey : ∑ i ∈ Aᶜ, y i = ∑ i ∈ Aᶜ, (w i).lo := sum_congr rfl fun i _ => hy i
    rw [ex, ey] at h
    rw [Bool.cond_false, ble_iff] at hθ
    have hθ : (θ : ℝ) ≤ p₁ := Nat.cast_le.2 hθ
    refine th_neg S0 hb.lo hθ (by linarith) (hi_sum hw A) (lo_sum hw Aᶜ) (add_nonneg (a0 _) (a0 _)) (thOK_neg eS h)
  · rw [sg_pos hs, sg_pos hs]
    have ex : ∑ i ∈ A, x i = ∑ i ∈ A, (w i).lo := sum_congr rfl fun i _ => hx i
    have ey : ∑ i ∈ Aᶜ, y i = ∑ i ∈ Aᶜ, (w i).hi := sum_congr rfl fun i _ => hy i
    rw [ex, ey] at h
    rw [Bool.cond_true, ble_iff] at hθ
    have hθ : (θ : ℝ) + p₂ ≤ S := by rw [eS, ← Nat.cast_add]; exact Nat.cast_le.2 hθ
    refine th_pos S0 hb.hi hθ (by positivity) (lo_sum hw A) (hi_sum hw Aᶜ) (add_nonneg (a0 _) (a0 _)) (thOK_pos eS h)

lemma la_ok (hb : Bias p₁ p₂ p S) (hw : ∀ i, 0 ≤ a i ∧ ((w i).lo : ℝ) ≤ a i * S ∧ a i * S ≤ (w i).hi) (hs : ∀ i, (w i).s = s)
    (hx : ∀ i, x i = bif s then (w i).lo else (w i).hi) (hy : ∀ i, y i = bif s then (w i).hi else (w i).lo) {lam : ℕ}
    {A : Finset (Fin j)} (h : laOK s p₁ p₂ lam (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i) = true) :
    -(lam / S * ∑ i, a i) ≤ off p (fun i => sg (w i) (a i)) A := by
  have S0 := hb.S0
  have eS := hb.eS
  have one : (p₂ : ℝ) ≤ S := by rw [eS]; exact Nat.cast_le.2 hb.one
  have a0 : ∀ A : Finset (Fin j), 0 ≤ ∑ i ∈ A, a i := fun A => sum_nonneg fun i _ => (hw i).1
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  rw [off_split, ← sum_add_sum_compl A a]
  cases s
  · rw [sg_neg hs, sg_neg hs]
    have ex : ∑ i ∈ A, x i = ∑ i ∈ A, (w i).hi := sum_congr rfl fun i _ => hx i
    have ey : ∑ i ∈ Aᶜ, y i = ∑ i ∈ Aᶜ, (w i).lo := sum_congr rfl fun i _ => hy i
    rw [ex, ey] at h
    refine la_neg S0 hb.lo (by positivity) (a0 _) (a0 _) (hi_sum hw A) (lo_sum hw Aᶜ) (laOK_neg eS h)
  · rw [sg_pos hs, sg_pos hs]
    have ex : ∑ i ∈ A, x i = ∑ i ∈ A, (w i).lo := sum_congr rfl fun i _ => hx i
    have ey : ∑ i ∈ Aᶜ, y i = ∑ i ∈ Aᶜ, (w i).hi := sum_congr rfl fun i _ => hy i
    rw [ex, ey] at h
    refine la_pos S0 hb.hi (by linarith) (a0 _) (a0 _) (lo_sum hw A) (hi_sum hw Aᶜ) (laOK_pos eS h)

end AK
