import KSums.SineBig
import AK.FindRoot
import AK.Target

/-!
# From the kernel runs of one box to all lists, and from boxes to `Closed`

`RunsG` collects the checks of a table. `RunsG.box`: the two first nodes and the target give the inequality for every bias of the box.
-/

namespace AK

open Real KSums

lemma nth_big {l : List ℕ} : ∀ {k : ℕ}, l.length ≤ k → nth l k = 0 := by
  induction l with
  | nil => intro k _; rfl
  | cons a l ih =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k => exact ih (by simpa using h)

/-- All checks of one table with `g₀`: `N` base rows. -/
structure RunsG (T : TabData) (g₀ : ℕ) (d : BD) (br : List BRow) (N : ℕ) : Prop where
  half : Nat.ble (2 * T.p₂) SS = true
  bd : d.check T.g T.p₁ T.p₂ = true
  sine : d.table
  small : smallG T g₀ = true
  rows : ∀ k < T.K, ∃ a n, a ≤ k ∧ k < a + n ∧ rowsG T g₀ a n = true
  len : Nat.ble T.W.length (T.K + 1) = true
  cant : cantRow T.g T.p₂ (nth T.b 0) = true
  base : ∀ j < N, ∃ a n, a ≤ j ∧ j < a + n ∧ d.rows T.g T.p₂ br T.b a n = true
  fits : d.fits T.g br T.K N T.h T.bi = true
  pos : Nat.blt 0 (nthB (d.f * T.g.G) br 0).m = true

/-- What a box gives: every list, at every bias between the ends and on the side `m` of `2/5`. -/
def BoxOK (p₁ p₂ m : ℕ) : Prop := ∀ p : ℝ, (p₁ : ℝ) ≤ p * (SS : ℕ) → p * (SS : ℕ) ≤ p₂ → (m = 0 → p < 2 / 5) → (m = 1 → p = 2 / 5) → (m = 2 → 2 / 5 < p) →
  1 / 3 < p → p < 1 / 2 → ∀ l, Fine p (low p + 1 / (SS : ℕ)) l

/-- **One box.** -/
theorem RunsG.box {T : TabData} {g₀ : ℕ} {d : BD} {br : List BRow} {N : ℕ} (h : RunsG T g₀ d br N) {C : SB} {x m j : ℕ} (hC : C = ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.m⟩)
    (hm : Nat.ble C.m 2 = true) (tgt : tgtOK C.m T.p₁ T.p₂ C.T x = true) (hlow : lowOK C.m T.p₁ T.p₂ g₀ = true) (top : C.top g₀ m j = true)
    (h4 : C.Cl (root true m)) (h5 : C.Cl (root false m)) : BoxOK T.p₁ T.p₂ C.m := by
  intro p q1 q2 m0 m1 m2 p3 p2 l
  have half := Nat.le_of_ble_eq_true h.half
  have hm := Nat.le_of_ble_eq_true hm
  have S0 : (0 : ℝ) < (SS : ℕ) := by norm_num [SS]
  have bias : Bias T.p₁ T.p₂ p (SS : ℕ) := ⟨S0, by unfold IsS; norm_num [SS], rfl, q1, q2, by omega⟩
  have hD : IsD ((DD : ℕ) : ℝ) := ⟨by norm_num [DD], rfl⟩
  have ok := BD.ok_of h.bd bias half hD (h.sine.err hD)
  have hv : 1 / 6 ≤ p * (1 - p) := by nlinarith
  have small := h.small
  unfold smallG at small
  simp only [Bool.and_eq_true] at small
  obtain ⟨⟨⟨g1, g2⟩, -⟩, -⟩ := small
  have g1 := Nat.le_of_ble_eq_true g1
  have g2 : 0 < T.g.G := Nat.le_of_ble_eq_true g2
  have tab := (TabOkG.mk h.small h.rows).valid ok (by linarith) p2.le hv bias half h.cant (Nat.le_of_ble_eq_true h.pos) h.base h.fits
  have t := tgt_ok bias (by linarith) (by linarith) hm m0 m1 m2 tgt
  have lw := low_ok bias (by linarith) (by linarith) hm m0 m1 m2 hlow
  have i0 : (0 : ℝ) < 1 / (SS : ℕ) := by positivity
  have e2 : (2 : ℝ) / (SS : ℕ) = 2 * (1 / (SS : ℕ)) := by ring
  rw [hC] at top h4 h5
  refine SB.all (C := ⟨T.g, T.p₁, T.p₂, T.h, T.W, C.T, C.m⟩) (S := (SS : ℕ)) (K := T.K) p3 p2 (fun n hn => ⟨bias, by linarith, p2.le, g1, g2, hn, ?_, m0, m1, m2⟩)
    (fun k hk => nth_big ((Nat.le_of_ble_eq_true h.len).trans hk)) g2 tab lw (by linarith) top h4 h5 l
  change (low p + 1 / (SS : ℕ)) * 65536 < C.T + 1
  rw [e2] at t
  generalize (1 : ℝ) / (SS : ℕ) = u at t i0 ⊢
  linarith

/-- Boxes one after another, on one side of `2/5`: from `a` to `b`. -/
def Chain (m a b : ℕ) : Prop := ∀ p : ℝ, (a : ℝ) ≤ p * (SS : ℕ) → p * (SS : ℕ) ≤ b → (m = 0 → p < 2 / 5) → (m = 1 → p = 2 / 5) → (m = 2 → 2 / 5 < p) →
  1 / 3 < p → p < 1 / 2 → ∀ l, Fine p (low p + 1 / (SS : ℕ)) l

lemma Chain.cons {m a b b' c : ℕ} (h : BoxOK a b m) (hb : b' ≤ b) (h' : Chain m b' c) : Chain m a c := fun p h1 h2 m0 m1 m2 p3 p2 => by
  rcases le_total (p * (SS : ℕ)) b with k | k
  · exact h p h1 k m0 m1 m2 p3 p2
  · exact h' p ((Nat.cast_le.2 hb).trans k) h2 m0 m1 m2 p3 p2

lemma Chain.one {m a b : ℕ} (h : BoxOK a b m) : Chain m a b := h

/-- **The computation gives `Closed`.** -/
theorem closed_of_chains {a b c d e f : ℕ} (h0 : Chain 0 a b) (h1 : Chain 1 c d) (h2 : Chain 2 e f) (a1 : 3 * a ≤ SS) (b1 : 2 * SS ≤ 5 * b) (c1 : 5 * c ≤ 2 * SS) (d1 : 2 * SS ≤ 5 * d)
    (e1 : 5 * e ≤ 2 * SS) (f1 : SS ≤ 2 * f) : Closed := by
  have S0 : (0 : ℝ) < (SS : ℕ) := by norm_num [SS]
  have a1 : 3 * (a : ℝ) ≤ (SS : ℕ) := by exact_mod_cast a1
  have b1 : 2 * ((SS : ℕ) : ℝ) ≤ 5 * b := by exact_mod_cast b1
  have c1 : 5 * (c : ℝ) ≤ 2 * (SS : ℕ) := by exact_mod_cast c1
  have d1 : 2 * ((SS : ℕ) : ℝ) ≤ 5 * d := by exact_mod_cast d1
  have e1 : 5 * (e : ℝ) ≤ 2 * (SS : ℕ) := by exact_mod_cast e1
  have f1 : ((SS : ℕ) : ℝ) ≤ 2 * f := by exact_mod_cast f1
  refine ⟨1 / (SS : ℕ), by positivity, fun p p3 p2 l => ?_⟩
  obtain ⟨S, eS⟩ : ∃ S : ℝ, S = (SS : ℕ) := ⟨_, rfl⟩
  rw [← eS] at S0 a1 b1 c1 d1 e1 f1
  have k3 := mul_lt_mul_of_pos_right p3 S0
  have k2 := mul_lt_mul_of_pos_right p2 S0
  rcases lt_trichotomy p (2 / 5) with h | h | h
  · have k := mul_lt_mul_of_pos_right h S0
    exact h0 p (by rw [← eS]; linarith) (by rw [← eS]; linarith) (fun _ => h) (fun h => by omega) (fun h => by omega) p3 p2 l
  · have k : p * S = 2 / 5 * S := by rw [h]
    exact h1 p (by rw [← eS]; linarith) (by rw [← eS]; linarith) (fun h => by omega) (fun _ => h) (fun h => by omega) p3 p2 l
  · have k := mul_lt_mul_of_pos_right h S0
    exact h2 p (by rw [← eS]; linarith) (by rw [← eS]; linarith) (fun h => by omega) (fun h => by omega) (fun _ => h) p3 p2 l

end AK
