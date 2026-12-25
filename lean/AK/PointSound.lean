import AK.Point
import AK.FindTie

/-!
# Ties at the single bias `2/5`: soundness

As `AK/FindTie.lean`, for the problems of `AK/Point.lean`. `PZ.run_ok` proves a problem from a run, `PZ.tie` gives the problem of the main search.
-/

namespace AK

open Real KSums

noncomputable section

variable {C : SB} {p S t : ℝ} {n : ℕ}

/-- The mean over the outcomes, for real values of the forms. -/
def Bz.F (p : ℝ) (X : List ℤ → ℝ) : Bz → ℝ
  | .val v => (v : ℝ) / 65536
  | .act f => X f
  | .nd l r => (1 - p) * l.F p X + p * r.F p X

lemma Vz_le {m : ℕ → ℕ → ℕ} (hm : ∀ {u v : ℕ} {A B : ℝ}, (u : ℝ) / 65536 ≤ A → (v : ℝ) / 65536 ≤ B → (m u v : ℝ) / 65536 ≤ (1 - p) * A + p * B)
    {X : List ℤ → ℕ} {Y : List ℤ → ℝ} (h : ∀ f, (X f : ℝ) / 65536 ≤ Y f) (b : Bz) : (b.V m X : ℝ) / 65536 ≤ b.F p Y := by
  induction b with
  | val v => exact le_of_eq rfl
  | act f => exact h f
  | nd l r il ir => exact hm il ir

/-- The claim of a problem for the variables `y` and the rest `l`. -/
def PZ.Good (K : PZ) (p t : ℝ) : Goal := fun y l => t < K.b.F p (fun f => pr p l (lin f y / K.E))

/-- The problem is proved. -/
def SB.ZOK (C : SB) (K : PZ) : Prop := ∀ p S t n, C.Ok p S t n → p = 2 / 5 → ∀ y l, y.length = K.d → l.length ≤ n → K.Good p t y l

/-! ### Forms -/

lemma lin_nil' (y : List ℝ) : lin [] y = 0 := by cases y <;> rfl

lemma lin_smul (c : ℝ) : ∀ (f : List ℤ) (y : List ℝ), lin f (y.map (c * ·)) = c * lin f y := by
  intro f
  induction f with
  | nil => intro y; simp [lin_nil']
  | cons a f ih =>
    intro y
    cases y with
    | nil => simp [lin]
    | cons b y => simp only [List.map_cons, lin, ih]; ring

lemma lin_combZ (x : List ℝ) : ∀ (f : List ℤ) (u : List (List ℤ)), lin (combZ f u) x = lin f (u.map (lin · x)) := by
  intro f
  induction f with
  | nil => intro u; simp [combZ, lin_nil']
  | cons a f ih =>
    intro u
    cases u with
    | nil => simp [combZ, lin]
    | cons v u => simp only [combZ, List.map_cons, lin, lin_axpy, ih]

lemma lin_scale (g : ℤ) (f : List ℤ) (y : List ℝ) : lin (axpy g f []) y = g * lin f y := by rw [lin_axpy, lin_nil', add_zero]

lemma lin_combD (x : List ℝ) (D : ℕ) (f : List ℤ) (u : List (List ℤ)) : lin f (u.map (lin · x / D)) = lin (combZ f u) x / D := by
  rw [lin_combZ, div_eq_inv_mul, ← lin_smul, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp]; rw [div_eq_inv_mul]

/-- The step of `dotZ` for one coefficient. -/
lemma coef_le {S y z : ℝ} {lo hi : ℕ} (eS : S = (SS : ℕ)) (h1 : (lo : ℝ) ≤ (y + 8) * S) (h2 : (y + 8) * S ≤ hi) {P M : ℕ} (h : (P : ℝ) - M ≤ z * S) :
    (∀ a : ℕ, ((P + a * lo : ℕ) : ℝ) - (M + a * (8 * SS) : ℕ) ≤ (z + ((Int.ofNat a : ℤ) : ℝ) * y) * S) ∧
      ∀ a : ℕ, ((P + (a + 1) * (8 * SS) : ℕ) : ℝ) - (M + (a + 1) * hi : ℕ) ≤ (z + ((Int.negSucc a : ℤ) : ℝ) * y) * S := by
  constructor
  · intro a
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 a0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← eS, Int.ofNat_eq_natCast, Int.cast_natCast]
    push_cast; linarith
  · intro a
    have a0 : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left h2 a0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← eS, Int.cast_negSucc]
    push_cast; linarith

lemma dotZ_val {S : ℝ} (eS : S = (SS : ℕ)) {k : ℕ → ℕ → ℕ} {Y : ℝ → ℝ} (h0 : ∀ z, 0 ≤ Y z) (hk : ∀ (P M : ℕ) (z : ℝ), (P : ℝ) - M ≤ z * S → (k P M : ℝ) / 65536 ≤ Y z) (f : List ℤ) :
    ∀ {ys : List WI} {y : List ℝ} {P M : ℕ} {z : ℝ}, By S ys y → (P : ℝ) - M ≤ z * S → ((dotZ k 0 f ys P M : ℕ) : ℝ) / 65536 ≤ Y (z + lin f y) := by
  have bad : ∀ z, ((0 : ℕ) : ℝ) / 65536 ≤ Y z := fun z => by simpa using h0 z
  induction f with
  | nil =>
    intro ys y P M z hy h
    cases ys with
    | nil => rw [lin_nil', add_zero]; exact hk P M z h
    | cons => exact bad _
  | cons c f ih =>
    intro ys y P M z hy h
    cases ys with
    | nil => exact bad _
    | cons w ys =>
      cases y with
      | nil => exact hy.elim
      | cons v y =>
        obtain ⟨h1, h2, h3⟩ := hy
        obtain ⟨g1, g2⟩ := coef_le eS h1 h2 h
        rw [lin, ← add_assoc]
        cases c with
        | ofNat a =>
          change ((frc (P + a * w.lo) fun P => frc (M + a * (8 * SS)) fun M => dotZ k 0 f ys P M : ℕ) : ℝ) / 65536 ≤ _
          rw [frc_eq, frc_eq]; exact ih h3 (g1 a)
        | negSucc a =>
          change ((frc (P + (a + 1) * (8 * SS)) fun P => frc (M + (a + 1) * w.hi) fun M => dotZ k 0 f ys P M : ℕ) : ℝ) / 65536 ≤ _
          rw [frc_eq, frc_eq]; exact ih h3 (g2 a)

lemma dotZ_bool {S : ℝ} (eS : S = (SS : ℕ)) {k : ℕ → ℕ → Bool} (f : List ℤ) :
    ∀ {ys : List WI} {y : List ℝ} {P M : ℕ} {z : ℝ}, By S ys y → (P : ℝ) - M ≤ z * S → dotZ k false f ys P M = true →
      ∃ P M, k P M = true ∧ (P : ℝ) - M ≤ (z + lin f y) * S := by
  induction f with
  | nil =>
    intro ys y P M z hy h hk
    cases ys with
    | nil => exact ⟨P, M, hk, by rw [lin_nil', add_zero]; exact h⟩
    | cons => exact absurd hk Bool.false_ne_true
  | cons c f ih =>
    intro ys y P M z hy h hk
    cases ys with
    | nil => exact absurd hk Bool.false_ne_true
    | cons w ys =>
      cases y with
      | nil => exact hy.elim
      | cons v y =>
        obtain ⟨h1, h2, h3⟩ := hy
        obtain ⟨g1, g2⟩ := coef_le eS h1 h2 h
        rw [lin, ← add_assoc]
        cases c with
        | ofNat a =>
          change (frc (P + a * w.lo) fun P => frc (M + a * (8 * SS)) fun M => dotZ k false f ys P M) = true at hk
          rw [frc_eq, frc_eq] at hk; exact ih h3 (g1 a) hk
        | negSucc a =>
          change (frc (P + (a + 1) * (8 * SS)) fun P => frc (M + (a + 1) * w.hi) fun M => dotZ k false f ys P M) = true at hk
          rw [frc_eq, frc_eq] at hk; exact ih h3 (g2 a) hk

lemma scl_le {S : ℝ} (S0 : 0 < S) (eS : S = (SS : ℕ)) {E : ℕ} (E0 : 0 < E) {P M : ℕ} {z : ℝ} (h : (P : ℝ) - M ≤ z * S) :
    ((P * SS / E : ℕ) : ℝ) - ((M * SS + E.pred) / E : ℕ) ≤ z / E * S * S := by
  have e0 : (0 : ℝ) < E := Nat.cast_pos.2 E0
  have a := Nat.cast_div_le (α := ℝ) (m := P * SS) (n := E)
  have b : ((M * SS : ℕ) : ℝ) / E ≤ (((M * SS + E.pred) / E : ℕ) : ℝ) := by
    rw [div_le_iff₀ e0]
    have := Nat.lt_div_mul_add (a := M * SS + E.pred) E0
    have e := Nat.succ_pred_eq_of_pos E0
    rw [← Nat.cast_mul]; refine Nat.cast_le.2 ?_
    generalize M * SS = x at this ⊢
    generalize (x + E.pred) / E * E = z at this ⊢
    omega
  rw [Nat.cast_mul, ← eS] at a b
  have c : (P : ℝ) * S / E - M * S / E ≤ z / E * S * S := by
    rw [← sub_div, div_le_iff₀ e0]
    have := mul_le_mul_of_nonneg_right h S0.le
    calc (P : ℝ) * S - M * S = (P - M) * S := by ring
      _ ≤ z * S * S := this
      _ = _ := by field_simp
  linarith

/-! ### Entering an inner problem -/

lemma entZ_ok {l : ℕ → ℕ → ℕ} {A D E p₁ p₂ q₁ q₂ : ℕ} (hp : p = 2 / 5) (A0 : 0 < A) (D0 : 0 < D) (E0 : 0 < E) (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hl : LOk l p S r) {u : List (List ℤ)}
    (full : List ℝ) (b : Bz) : ∀ {ws : List WI} {as xs : List ℝ} {x : List ℤ} {P M P' M' : ℕ} {α β : ℝ}, entZ l A D E p₁ p₂ q₁ q₂ u b ws x P M P' M' = true → Bd S ws as →
      full = (sgs ws as).reverse ++ xs → lin x xs = 5 * A * (α - p * β) → (P : ℝ) - M ≤ α * S * S - p₁ * (β * S) → (P' : ℝ) - M' ≤ α * S * S - p₂ * (β * S) →
      b.F p (fun f => pr p r (lin f (u.map (lin · full / D)) / E)) ≤ pr p (sgs ws as ++ r) (α - p * β) := by
  have S0 := hb.b.S0
  induction b with
  | val v =>
    intro ws as xs x P M P' M' α β h hc ef hx h1 h2
    cases ws with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      have h : (v : ℝ) ≤ ev l p₁ p₂ q₁ q₂ [] P M P' M' := Nat.cast_le.2 (Nat.le_of_ble_eq_true h)
      have k := ev_le hb hl (ws := []) (as := []) trivial P M P' M' _ _ h1 h2
      rw [show (α * S - p * (β * S)) / S = α - p * β by field_simp] at k
      have e : sgs [] as = [] := by cases as <;> rfl
      rw [e]
      change (v : ℝ) / 65536 ≤ pr p r _
      refine le_trans ?_ k
      gcongr
  | act f =>
    intro ws as xs x P M P' M' α β h hc ef hx h1 h2
    cases ws with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      have h : (Nat.beq f.length u.length && eqP (axpy (5 * A) (combZ f u) []) (axpy (D * E) x [])) = true := h
      rw [Bool.and_eq_true] at h
      have e : sgs [] as = [] := by cases as <;> rfl
      rw [e] at ef ⊢
      have k := lin_eqP xs h.2
      rw [lin_scale, lin_scale, hx] at k
      push_cast at k
      have a0 : (0 : ℝ) < A := Nat.cast_pos.2 A0
      have d0 : (0 : ℝ) < D := Nat.cast_pos.2 D0
      have e0 : (0 : ℝ) < E := Nat.cast_pos.2 E0
      change pr p r _ ≤ pr p r _
      rw [ef, List.reverse_nil, List.nil_append, lin_combD]
      refine le_of_eq (congrArg _ ?_)
      rw [div_div, div_eq_iff (by positivity)]
      refine mul_left_cancel₀ (by positivity : (5 * A : ℝ) ≠ 0) ?_
      rw [k]; ring
  | nd bl br il ir =>
    intro ws as xs x P M P' M' α β h hc ef hx h1 h2
    cases ws with
    | nil => exact absurd h Bool.false_ne_true
    | cons w ws =>
      cases as with
      | nil => exact hc.elim
      | cons a as =>
        obtain ⟨a0, c1, c2, c3⟩ := hc
        have e1 := hb.q1
        have e2 := hb.q2
        have f0 : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg _
        have f0' : (0 : ℝ) ≤ p₂ := Nat.cast_nonneg _
        have g0 : (0 : ℝ) ≤ S - p₁ := by rw [← e1]; exact Nat.cast_nonneg _
        have g0' : (0 : ℝ) ≤ S - p₂ := by rw [← e2]; exact Nat.cast_nonneg _
        have l1 := mul_le_mul_of_nonneg_left c1 f0
        have l1' := mul_le_mul_of_nonneg_left c1 f0'
        have l2 := mul_le_mul_of_nonneg_left c1 g0
        have l2' := mul_le_mul_of_nonneg_left c1 g0'
        have u1 := mul_le_mul_of_nonneg_left c2 f0
        have u1' := mul_le_mul_of_nonneg_left c2 f0'
        have u2 := mul_le_mul_of_nonneg_left c2 g0
        have u2' := mul_le_mul_of_nonneg_left c2 g0'
        have ef' : full = (sgs ws as).reverse ++ (sg w a :: xs) := by rw [ef, sgs, List.reverse_cons, List.append_assoc]; rfl
        have two : bl.F p (fun f => pr p r (lin f (u.map (lin · full / D)) / E)) ≤ pr p (sgs ws as ++ r) (α - p * β - p * sg w a) ∧
            br.F p (fun f => pr p r (lin f (u.map (lin · full / D)) / E)) ≤ pr p (sgs ws as ++ r) (α - p * β + (1 - p) * sg w a) := by
          have z0 : α - p * β - p * sg w a = α - p * (β + sg w a) := by ring
          have z1 : α - p * β + (1 - p) * sg w a = α + sg w a - p * (β + sg w a) := by ring
          rw [z0, z1]
          have x0 : lin (-2 * (A : ℤ) :: x) (sg w a :: xs) = 5 * A * (α - p * (β + sg w a)) := by
            rw [lin, hx, hp]; push_cast; ring
          have x1 : lin (3 * (A : ℤ) :: x) (sg w a :: xs) = 5 * A * (α + sg w a - p * (β + sg w a)) := by
            rw [lin, hx, hp]; push_cast; ring
          obtain ⟨sw, lo, hi⟩ := w
          cases sw
          · have h : ((frc (P + p₁ * lo) fun P => frc (P' + p₂ * lo) fun P' => entZ l A D E p₁ p₂ q₁ q₂ u bl ws (-2 * A :: x) P M P' M') &&
              frc (M + q₁ * hi) fun M => frc (M' + q₂ * hi) fun M' => entZ l A D E p₁ p₂ q₁ q₂ u br ws (3 * A :: x) P M P' M') = true := h
            simp only [frc_eq, Bool.and_eq_true] at h
            have e : sg ⟨false, lo, hi⟩ a = -a := by simp [sg]
            rw [e] at ef' x0 x1 ⊢
            dsimp only at *
            constructor
            · refine il h.1 c3 ef' x0 ?_ ?_ <;> push_cast <;> linarith
            · refine ir h.2 c3 ef' x1 ?_ ?_ <;> push_cast <;> (first | rw [e1] | rw [e2]) <;> linarith
          · have h : ((frc (M + p₁ * hi) fun M => frc (M' + p₂ * hi) fun M' => entZ l A D E p₁ p₂ q₁ q₂ u bl ws (-2 * A :: x) P M P' M') &&
              frc (P + q₁ * lo) fun P => frc (P' + q₂ * lo) fun P' => entZ l A D E p₁ p₂ q₁ q₂ u br ws (3 * A :: x) P M P' M') = true := h
            simp only [frc_eq, Bool.and_eq_true] at h
            have e : sg ⟨true, lo, hi⟩ a = a := by simp [sg]
            rw [e] at ef' x0 x1 ⊢
            dsimp only at *
            constructor
            · refine il h.1 c3 ef' x0 ?_ ?_ <;> push_cast <;> linarith
            · refine ir h.2 c3 ef' x1 ?_ ?_ <;> push_cast <;> (first | rw [e1] | rw [e2]) <;> linarith
        have q0 : 0 ≤ 1 - p := by linarith [hb.h1]
        rw [sgs, List.cons_append, pr_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left two.1 q0) (mul_le_mul_of_nonneg_left two.2 hb.h0)

lemma entZK_ok {l : ℕ → ℕ → ℕ} {A D E p₁ p₂ q₁ q₂ : ℕ} (hp : p = 2 / 5) (A0 : 0 < A) (D0 : 0 < D) (E0 : 0 < E) (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hl : LOk l p S r) {u : List (List ℤ)}
    {ys ws : List WI} {y as : List ℝ} (hy : By S ys y) (hw : Bd S ws as) (b : Bz) : ∀ {b' : Bz},
      entZK (fun b' x P M => entZ l A D E p₁ p₂ q₁ q₂ u b' ws x P M P M) (fun f k => dotZ (sclZ A k) false f ys 0 0) b b' = true →
        b'.F p (fun f => pr p r (lin f (u.map (lin · ((sgs ws as).reverse ++ y) / D)) / E)) ≤ b.F p (fun f => pr p (sgs ws as ++ r) (lin f y / A)) := by
  have S0 := hb.b.S0
  have a0 : (0 : ℝ) < A := Nat.cast_pos.2 A0
  induction b with
  | val v =>
    intro b' h
    cases b' with
    | val v' =>
      have : (v' : ℝ) ≤ v := Nat.cast_le.2 (Nat.le_of_ble_eq_true h)
      change (v' : ℝ) / 65536 ≤ (v : ℝ) / 65536
      gcongr
    | act => exact absurd h Bool.false_ne_true
    | nd => exact absurd h Bool.false_ne_true
  | act f =>
    intro b' h
    have h : dotZ (sclZ A fun P M => entZ l A D E p₁ p₂ q₁ q₂ u b' ws (axpy 5 f []) P M P M) false f ys 0 0 = true := h
    obtain ⟨P, M, g, g1⟩ := dotZ_bool hb.b.eS f (z := 0) hy (by simp) h
    unfold sclZ at g
    rw [frc_eq, frc_eq] at g
    have g2 := scl_le S0 hb.b.eS A0 g1
    rw [zero_add] at g2
    have k := entZ_ok hp A0 D0 E0 hb hl _ b' (α := lin f y / A) (β := 0) (xs := y) g hw rfl (by rw [lin_scale]; push_cast; field_simp; ring)
      (by rw [zero_mul, mul_zero, sub_zero]; exact g2) (by rw [zero_mul, mul_zero, sub_zero]; exact g2)
    rw [mul_zero, sub_zero] at k
    exact k
  | nd bl br il ir =>
    intro b' h
    cases b' with
    | val => exact absurd h Bool.false_ne_true
    | act => exact absurd h Bool.false_ne_true
    | nd l' r' =>
      have h := (Bool.and_eq_true _ _).mp h
      have q0 : 0 ≤ 1 - p := by linarith [hb.h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (il h.1) q0) (mul_le_mul_of_nonneg_left (ir h.2) hb.h0)

lemma PZ.win_ok (hC : C.Ok p S t n) {K : PZ} {X : List ℤ → ℕ} {y l : List ℝ} {q₁ q₂ : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂)
    (h : Nat.blt C.T (K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X) = true) (hX : ∀ f, (X f : ℝ) / 65536 ≤ pr p l (lin f y / K.E)) : K.Good p t y l := by
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, by linarith [hC.half], e1, e2⟩
  have k := Vz_le (p := p) (m := mixi C.p₁ C.p₂ q₁ q₂) (fun a b => mixi_le hb4 a b) hX K.b
  have h : C.T < K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X := blt_lt h
  refine lt_of_lt_of_le ?_ k
  rw [lt_div_iff₀ (by norm_num)]
  have : (C.T : ℝ) + 1 ≤ K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X := by exact_mod_cast h
  linarith [hC.ht]

lemma PZ.leaf_ok (hC : C.Ok p S t n) (hp : p = 2 / 5) (K : PZ) (E0 : 0 < K.E) {Ks : List PZ} (hK : ∀ K ∈ Ks, C.ZOK K) {q₁ q₂ : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂) :
    (K.leaf C Ks q₁ q₂).Ok S (fun y l => l.length ≤ n → K.Good p t y l) := by
  intro k i j r₂ r₁ ys ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2 hn
  have S0 := hC.b.S0
  have p1 : p ≤ 1 := by linarith [hC.half]
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, p1, e1, e2⟩
  have hn' : r.length ≤ n := by rw [List.length_append] at hn; omega
  unfold PZ.leaf at h
  rw [Bool.and_eq_true, frc_eq] at h
  have lk := lookF_le hC h.1 hn' h1 h2 fun v hv => (mul_le_mul_of_nonneg_right (hr v hv) S0.le).trans hb
  have h := h.2
  cases k with
  | zero =>
    obtain ⟨K', KK, h⟩ := pick_ok h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
    have e := entZK_ok hp E0 (blt_lt k2) (blt_lt k3) hb4 lk hy (hc.bd b0) K.b k4
    exact (hK K' KK p S t n hC hp _ r (by rw [List.length_map]; exact Nat.eq_of_beq_eq_true k1) hn').trans_le e
  | succ k =>
    refine PZ.win_ok hC e1 e2 h fun f => ?_
    have k := dotZ_val hC.b.eS (k := sclZ K.E fun P M => ev (lookF C.g (nth C.W j) r₂ r₁) C.p₁ C.p₂ q₁ q₂ ws P M P M) (Y := fun z => pr p (sgs ws as ++ r) (z / K.E))
      (fun z => pr_nonneg hC.p0 p1 _ _) (fun P M z g => ?_) f (P := 0) (M := 0) (z := 0) hy (by simp)
    · simpa using k
    · unfold sclZ
      rw [frc_eq, frc_eq]
      have g2 := scl_le S0 hC.b.eS E0 g
      have := ev_le hb4 lk (hc.bd b0) _ _ _ _ (z / K.E * S) 0 (by rw [mul_zero, sub_zero]; exact g2) (by rw [mul_zero, sub_zero]; exact g2)
      rwa [mul_zero, sub_zero, mul_div_cancel_right₀ _ S0.ne'] at this

lemma PZ.Good.of_smul {K : PZ} {c : ℝ} (hc : 0 < c) {y l : List ℝ} (h : K.Good p t (y.map (c * ·)) (l.map (c * ·))) : K.Good p t y l := by
  unfold PZ.Good at h ⊢
  simpa only [lin_smul, mul_div_assoc, pr_smul p hc] using h

/-- **A run of the checker proves the problem**, given its inner problems. -/
theorem PZ.run_ok {K : PZ} {Ks : List PZ} {a : Tr} {fs : List (Tr × Tr)} (h0 : nth C.h 0 = 0) (hK : ∀ K ∈ Ks, C.ZOK K) (h : K.run C Ks a fs = true) : C.ZOK K := by
  intro p S t n hC hp y l hy hl
  have S0 := hC.b.S0
  have eS := hC.b.eS
  unfold PZ.run at h
  rw [SB.eval_eq, Bool.and_eq_true, frc_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨E0, ⟨h1, h2⟩, h3⟩ := h
  have h3 := allBelow_iff.1 h3
  have lf := PZ.leaf_ok hC hp K (blt_lt E0) hK (q₁ := SS - C.p₁) (q₂ := SS - C.p₂) rfl rfl
  have hp' : ∀ (y l l' : List ℝ), l.Perm l' → (l.length ≤ n → K.Good p t y l) → l'.length ≤ n → K.Good p t y l' := fun y l l' e g hl => by
    have g := g (e.length_eq.trans_le hl)
    unfold PZ.Good at g ⊢; simpa only [pr_perm p e] using g
  by_cases y0 : ∀ v ∈ y, v = 0
  · refine PZ.win_ok hC rfl rfl h1 fun f => ?_
    have : ∀ (f : List ℤ) (y : List ℝ), (∀ v ∈ y, v = 0) → lin f y = 0 := by
      intro f
      induction f with
      | nil => intro y _; exact lin_nil' y
      | cons c f ih =>
        intro y h
        cases y with
        | nil => rfl
        | cons a y => simp only [lin, h a List.mem_cons_self, ih y fun v hv => h v (List.mem_cons_of_mem _ hv), mul_zero, add_zero]
    rw [this f y y0, zero_div]; exact hC.zero h0 hl
  push Not at y0
  obtain ⟨v₀, hv₀, v0⟩ := y0
  obtain ⟨v, y', hp'', hm⟩ := exists_max_abs (List.ne_nil_of_mem hv₀)
  have vy : v ∈ y := hp''.symm.subset List.mem_cons_self
  have vp : 0 < |v| := (abs_pos.2 v0).trans_le (hm v₀ hv₀)
  have cap : ∀ {c b : ℝ}, 0 ≤ b → c ^ 2 * sq2 l ≤ b ^ 2 → ∀ w ∈ l.map (c * ·), |w| ≤ b := fun {c b} b0 h w hw => by
    have := sq_le_sq2 hw
    rw [sq2_smul] at this
    exact abs_le_of_sq_le_sq (this.trans h) b0
  by_cases big : |v| ≤ 8 * √(sq2 l)
  · have ρ0 : 0 < √(sq2 l) := by linarith
    have ρ2 : √(sq2 l) ^ 2 = sq2 l := sq_sqrt (sq2_nonneg l)
    generalize √(sq2 l) = ρ at big ρ0 ρ2
    have c0 := inv_pos.2 ρ0
    have n1 : ρ⁻¹ ^ 2 * sq2 l = 1 := by rw [← ρ2]; field_simp
    refine PZ.Good.of_smul c0 ?_
    have cb : By S (cube K.d) (y.map (ρ⁻¹ * ·)) := by
      have := By.cube S0 eS (y := y.map (ρ⁻¹ * ·)) fun w hw => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        rw [abs_mul, abs_of_pos c0, inv_mul_le_iff₀ ρ0]; linarith [hm x hx]
      rwa [List.length_map, hy] at this
    exact Tr.sound S0 eS lf hp' a h2 _ cb [] 1 _ zero_le_one (le_refl (1 : ℝ)) (by rw [one_mul, eS]) (cap zero_le_one (by rw [n1]; norm_num))
      (by rw [sq2_smul, n1, one_mul, eS]) (by rw [sq2_smul, n1, one_mul, eS]) (by simpa [sgs] using hl)
  · have big := not_le.1 big
    have c0 := inv_pos.2 vp
    have s2 : |v|⁻¹ ^ 2 * sq2 l ≤ (1 / 8) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) big.le 2
      rw [mul_pow, sq_sqrt (sq2_nonneg l)] at this
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; linarith
    refine PZ.Good.of_smul c0 ?_
    obtain ⟨b, hb, s, B⟩ := By.face S0 eS (y := y.map (|v|⁻¹ * ·)) (v := |v|⁻¹ * v) (fun w hw => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      rw [abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ vp, mul_one]; exact hm x hx) (List.mem_map.2 ⟨v, vy, rfl⟩)
      (by rw [abs_mul, abs_inv, abs_abs]; exact inv_mul_cancel₀ vp.ne')
    rw [List.length_map, hy] at hb B
    obtain ⟨f, -, h3⟩ := pick_ok (h3 b hb)
    rw [Bool.and_eq_true] at h3
    have e64 : S / 64 ≤ ((Nat.div SS 64 : ℕ) : ℝ) := by rw [eS]; norm_num [SS]
    have e8 : 1 / 8 * S ≤ ((Nat.div SS 8 : ℕ) : ℝ) := by rw [eS]; norm_num [SS]
    have t2 : sq2 (l.map (|v|⁻¹ * ·)) * S ≤ ((Nat.div SS 64 : ℕ) : ℝ) := by
      refine le_trans ?_ e64
      rw [sq2_smul]; have := mul_le_mul_of_nonneg_right s2 S0.le; linarith
    have t1 : ((0 : ℕ) : ℝ) ≤ sq2 (l.map (|v|⁻¹ * ·)) * S := by rw [Nat.cast_zero]; exact mul_nonneg (sq2_nonneg _) S0.le
    cases s
    · exact Tr.sound S0 eS lf hp' f.1 h3.1 _ B [] (1 / 8) _ (by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num) e8 (cap (by norm_num) s2) t1 t2 (by simpa [sgs] using hl)
    · exact Tr.sound S0 eS lf hp' f.2 h3.2 _ B [] (1 / 8) _ (by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num) e8 (cap (by norm_num) s2) t1 t2 (by simpa [sgs] using hl)

/-! ### The problem of the main search -/

lemma trB_ok (hp : p = 2 / 5) {D E : ℕ} (D0 : 0 < D) (E0 : 0 < E) (h0 : 0 ≤ p) (_ : p ≤ 1) {u : List (List ℤ)} (y l : List ℝ) (b : Bs) : ∀ {b' : Bz}, trB D E u b b' = true →
    b'.F p (fun f => pr p l (lin f (u.map (lin · y / D)) / E)) ≤ b.F p (fun f => pr p l (fv p f y)) 0 := by
  induction b with
  | val v =>
    intro b' h
    cases b' with
    | val v' =>
      have : (v' : ℝ) ≤ v := Nat.cast_le.2 (Nat.le_of_ble_eq_true h)
      change (v' : ℝ) / 65536 ≤ (v : ℝ) / 65536
      gcongr
    | act => exact absurd h Bool.false_ne_true
    | nd => exact absurd h Bool.false_ne_true
  | act f =>
    intro b' h
    cases b' with
    | val => exact absurd h Bool.false_ne_true
    | nd => exact absurd h Bool.false_ne_true
    | act f' =>
      have k := lin_eqP y (show eqP _ _ = true from h)
      rw [lin_scale, lin_scale, lin_axpy, lin_scale] at k
      push_cast at k
      have d0 : (0 : ℝ) < D := Nat.cast_pos.2 D0
      have e0 : (0 : ℝ) < E := Nat.cast_pos.2 E0
      change pr p l _ ≤ pr p l _
      refine le_of_eq (congrArg _ ?_)
      rw [lin_combD, fv_lin, div_div, div_eq_iff (by positivity), hp]
      linarith
  | nd bl br il ir =>
    intro b' h
    cases b' with
    | val => exact absurd h Bool.false_ne_true
    | act => exact absurd h Bool.false_ne_true
    | nd l' r' =>
      have h := (Bool.and_eq_true _ _).mp h
      exact add_le_add (mul_le_mul_of_nonneg_left (il h.1) (by linarith)) (mul_le_mul_of_nonneg_left (ir h.2) h0)

/-- **A problem at the point in few variables gives the problem in the weights.** -/
theorem PZ.tie {Z : PZ} {K : PB} (hm : C.m = 1) (hZ : C.ZOK Z) (h : Z.trans K = true) : C.TieOK K := by
  intro p S t n hC y l _ hl
  unfold PZ.trans at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := h
  have hp := hC.eq hm
  exact (hZ p S t n hC hp _ l (by rw [List.length_map]; exact Nat.eq_of_beq_eq_true k1) hl).trans_le
    (trB_ok hp (blt_lt k2) (blt_lt k3) hC.p0 (by linarith [hC.half]) y l K.b k4)

end

end AK
