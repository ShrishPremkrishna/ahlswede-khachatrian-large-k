import KSums.Checks

/-!
# Tables that use induction on the number of weights

As `KSums/TableSound.lean` and `KSums/Checks.lean`, with one more reason for an entry: at offsets `≥ 0` an entry may be at most `g₀`, a number that is known to be a
lower bound at offset 0 for all shorter lists. In the search a list of `n + 1` weights is met only through the rest after its largest weight, a list of `n` weights.
For the whole list the entries above `g₀` are valid already; this closes the search where the rest is large.
-/

namespace AK

open Real KSums

/-! ### Computable part -/

/-- One row `u` against the next row `u'`, a valid base row `b`, the number `g₀` and the row `w` for the remaining weights. -/
def rowG (g : Grid) (g₀ p₁ p₂ : ℕ) (c : Cell) (u u' b w : ℕ) : Bool :=
  allBelow (g.I₁ + 1) fun i => frc (fld u i) fun v => Nat.ble v (fld u' i) && (Nat.ble v (fld b i) || (Nat.ble g.I₀ i && Nat.ble v g₀) || stepOK g p₁ p₂ c w i v)

/-- The last row: base row or `g₀`. -/
def lastG (g : Grid) (g₀ u b : ℕ) : Bool :=
  allBelow (g.I₁ + 1) fun i => frc (fld u i) fun v => Nat.ble v (fld b i) || (Nat.ble g.I₀ i && Nat.ble v g₀)

/-- Everything but the rows. -/
def smallG (T : TabData) (g₀ : ℕ) : Bool :=
  Nat.ble T.g.I₀ T.g.I₁ && Nat.blt 0 T.g.G && lastG T.g g₀ (nth T.W T.K) (T.base T.K) && allBelow T.K fun k =>
    (nthC T.cell k).ok && Nat.beq (nthC T.cell k).h₀ (nth T.h k) && Nat.beq (nthC T.cell k).h₁ (nth T.h (k + 1)) && Nat.ble (nth T.J k) T.K &&
      (Nat.beq (nth T.h (nth T.J k)) 0 || Nat.ble (SS * SS + nth T.h (nth T.J k) * nth T.h (nth T.J k)) (nth T.h k * nth T.h k))

/-- The rows `a ≤ k < a + n`. -/
def rowsG (T : TabData) (g₀ a n : ℕ) : Bool := allBelow n fun k => frc (k + a) fun k =>
  frc (nth T.W k) fun u => frc (nth T.W (k + 1)) fun u' => frc (T.base k) fun b => frc (nth T.W (nth T.J k)) fun w =>
    rowG T.g g₀ T.p₁ T.p₂ (nthC T.cell k) u u' b w

/-! ### Soundness -/

/-- As `TabVal`, but entries up to `g₀` at offsets `≥ 0` say nothing. -/
def TabG (p : ℝ) (g : Grid) (g₀ n : ℕ) (Q : ℝ) (w : ℕ) : Prop :=
  ∀ l : List ℝ, l.length ≤ n → sq2 l = 1 → (∀ v ∈ l, v ^ 2 * Q ≤ 1) → ∀ i ≤ g.I₁, ∀ z : ℝ, (i : ℝ) - g.I₀ ≤ z * g.G →
    (g.I₀ ≤ i ∧ fld w i ≤ g₀) ∨ (fld w i : ℝ) / 65536 ≤ pr p l z

/-- `g₀` is a lower bound at offset 0 for lists of at most `n` weights. -/
def Low (p : ℝ) (g₀ n : ℕ) : Prop := ∀ l : List ℝ, l.length ≤ n → (g₀ : ℝ) / 65536 ≤ pr p l 0

lemma mono16 {a b : ℕ} (h : a ≤ b) : (a : ℝ) / 65536 ≤ (b : ℝ) / 65536 := by
  have : (a : ℝ) ≤ b := Nat.cast_le.2 h
  gcongr

lemma TabG.full {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : Grid} (hG : 0 < g.G) {g₀ n : ℕ} {Q : ℝ} {w : ℕ} (h : TabG p g g₀ n Q w) (hl : Low p g₀ n) :
    TabVal p g n Q w := by
  intro l h1' h2 h3 i hi z hz
  rcases h l h1' h2 h3 i hi z hz with ⟨a, b⟩ | h
  · have G0 : (0 : ℝ) < g.G := by exact_mod_cast hG
    have a' : (g.I₀ : ℝ) ≤ i := by exact_mod_cast a
    have z0 : 0 ≤ z := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ z * g.G) G0
    exact ((mono16 b).trans (hl l h1')).trans (pr_mono h0 h1 l z0)
  · exact h

lemma TabG.of {p : ℝ} {g : Grid} {g₀ n : ℕ} {Q : ℝ} {w : ℕ} (h : TabVal p g n Q w) : TabG p g g₀ n Q w :=
  fun l h1 h2 h3 i hi z hz => Or.inr (h l h1 h2 h3 i hi z hz)

/-- One row. -/
lemma rowG_val {p₁ p₂ : ℕ} {p S : ℝ} (hb : Bias p₁ p₂ p S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : Grid} (hg : g.I₀ ≤ g.I₁) (hG : 0 < g.G) {n g₀ : ℕ}
    {Q : ℝ} {c : Cell} {u u' b w : ℕ} (hr : rowG g g₀ p₁ p₂ c u u' b w = true) (hc : c.Real S) (hw : TabVal p g n Q w)
    (hu' : TabG p g g₀ (n + 1) (1 + (c.h₁ / S) ^ 2) u') (hB : TabVal p g (n + 1) (1 + (c.h₀ / S) ^ 2) b)
    (hQ : Q ≤ 1 ∨ Q ≤ (c.h₀ / S) ^ 2) (Q0 : 0 ≤ Q) : TabG p g g₀ (n + 1) (1 + (c.h₀ / S) ^ 2) u := by
  intro l hl hs hv i hi z hz
  unfold rowG at hr
  have := allBelow_iff.1 hr i (Nat.lt_succ_of_le hi)
  simp only [frc_eq, Bool.and_eq_true, Bool.or_eq_true, ble_iff] at this
  obtain ⟨h1, h2⟩ := this
  rcases h2 with (h2 | h2) | h2
  · exact Or.inr ((mono16 h2).trans (hB l hl hs hv i hi z hz))
  · exact Or.inl h2
  have ne : l ≠ [] := by rintro rfl; simp [sq2] at hs
  obtain ⟨v, t, hp, hm⟩ := exists_max_abs ne
  have hvl : v ∈ l := hp.mem_iff.2 (by simp)
  have v0 : v ≠ 0 := by
    rintro rfl
    have hst : (0 : ℝ) ^ 2 + sq2 t = 1 := by rw [← sq2_cons, ← sq2_perm hp, hs]
    have : sq2 l = 0 := by
      unfold sq2
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      have : u = 0 := by simpa using hm u hu
      simp [this]
    linarith
  rcases le_total (v ^ 2 * (1 + (c.h₁ / S) ^ 2)) 1 with b1 | b1
  · rcases hu' l hl hs (fun x hx => le_trans (by have : x ^ 2 ≤ v ^ 2 := sq_le_sq.2 (hm x hx); gcongr) b1) i hi z hz with ⟨a, b⟩ | h
    · exact Or.inl ⟨a, h1.trans b⟩
    · exact Or.inr ((mono16 h1).trans h)
  · exact Or.inr (stepOK_le hb hp0 hp1 hg hG hw hc hp v0 hs hm (by have := hp.length_eq; simp at this; omega) hQ Q0 (hv v hvl) b1 h2 hz)

/-- What `smallG` and the rows give. -/
structure TabOkG (T : TabData) (g₀ : ℕ) : Prop where
  small : smallG T g₀ = true
  rows : ∀ k < T.K, ∃ a n, a ≤ k ∧ k < a + n ∧ rowsG T g₀ a n = true

/-- **Soundness of the table**: lists of `n + 1` weights, given `g₀` for lists of `n` weights. -/
theorem TabOkG.sound {T : TabData} {g₀ : ℕ} (h : TabOkG T g₀) {p S : ℝ} (hb : Bias T.p₁ T.p₂ p S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hB : ∀ k ≤ T.K, ∀ n, TabVal p T.g n (1 + (nth T.h k / S) ^ 2) (T.base k)) :
    ∀ n, (∀ m < n, Low p g₀ m) → ∀ k ≤ T.K, TabG p T.g g₀ n (1 + (nth T.h k / S) ^ 2) (nth T.W k) := by
  have S0 := hb.S0
  have hs := h.small
  unfold smallG at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  have hg := Nat.le_of_ble_eq_true h1
  have hG : 0 < T.g.G := Nat.le_of_ble_eq_true h2
  have h4 := allBelow_iff.1 h4
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h4
  intro n
  induction n with
  | zero =>
    intro _ k _ l hl hs
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at hs; simp [sq2] at hs
  | succ n ih =>
    intro low
    have ih := ih fun m hm => low m (by omega)
    suffices H : ∀ d k, k + d = T.K → TabG p T.g g₀ (n + 1) (1 + (nth T.h k / S) ^ 2) (nth T.W k) from
      fun k hk => H (T.K - k) k (by omega)
    intro d
    induction d with
    | zero =>
      intro k hk
      have : k = T.K := by omega
      rw [this]
      intro l a1 a2 a3 i hi z hz
      have e := allBelow_iff.1 h3 i (Nat.lt_succ_of_le hi)
      simp only [frc_eq, Bool.and_eq_true, Bool.or_eq_true, ble_iff] at e
      rcases e with e | e
      · exact Or.inr ((mono16 e).trans (hB _ le_rfl _ l a1 a2 a3 i hi z hz))
      · exact Or.inl e
    | succ d ihd =>
      intro k hk
      have kK : k < T.K := by omega
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, j1⟩, j2⟩ := h4 k kK
      have c2 := Nat.eq_of_beq_eq_true c2
      have c3 := Nat.eq_of_beq_eq_true c3
      have j1 := Nat.le_of_ble_eq_true j1
      have j2 := j2.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
      obtain ⟨a, m, a1, a2, r⟩ := h.rows k kK
      have r := allBelow_iff.1 r (k - a) (by omega)
      simp only [frc_eq] at r
      rw [Nat.sub_add_cancel a1] at r
      have := rowG_val hb hp0 hp1 hg hG r (Cell.ok_real c1 S0 hb.eS) ((ih _ j1).full hp0 hp1 hG (low n (Nat.lt_succ_self n)))
        (by rw [c3]; exact ihd (k + 1) (by omega)) (by rw [c2]; exact hB k kK.le _) ?_ (by positivity)
      · rwa [c2] at this
      · rw [c2]
        rcases j2 with j | j
        · left; rw [j]; simp
        · right
          have e := hb.eS
          generalize SS = N at j e
          subst e
          have j' : (N : ℝ) * N + nth T.h (nth T.J k) * nth T.h (nth T.J k) ≤ nth T.h k * nth T.h k := by exact_mod_cast j
          have e1 : 1 + ((nth T.h (nth T.J k) : ℝ) / N) ^ 2 = (N * N + nth T.h (nth T.J k) * nth T.h (nth T.J k)) / (N * N) := by field_simp
          have e2 : ((nth T.h k : ℝ) / N) ^ 2 = nth T.h k * nth T.h k / (N * N) := by field_simp
          rw [e1, e2]; gcongr

/-- **A table that passes all checks**: `KSums.TabData.sound` with `g₀`. -/
theorem TabOkG.valid {T : TabData} {g₀ : ℕ} (h : TabOkG T g₀) {d : BD} {D p : ℝ} (hd : d.Ok T.g D p) (h0 : 0 < p) (h1 : p ≤ 1 / 2) (hv : 1 / 6 ≤ p * (1 - p)) {S : ℝ}
    (hb : Bias T.p₁ T.p₂ p S) (half : 2 * T.p₂ ≤ SS) {br : List BRow} {N : ℕ} (hc : cantRow T.g T.p₂ (nth T.b 0) = true) (hm : 0 < (nthB (d.f * T.g.G) br 0).m)
    (hr' : ∀ j < N, ∃ a n, a ≤ j ∧ j < a + n ∧ d.rows T.g T.p₂ br T.b a n = true) (hf : d.fits T.g br T.K N T.h T.bi = true) :
    ∀ n, (∀ m < n, Low p g₀ m) → ∀ k ≤ T.K, TabG p T.g g₀ n (1 + (nth T.h k / S) ^ 2) (nth T.W k) := by
  refine h.sound hb h0.le (by linarith) fun k hk n => ?_
  have f := allBelow_iff.1 hf k (Nat.lt_succ_of_le hk)
  simp only [Bool.and_eq_true] at f
  have f1 := Nat.le_of_ble_eq_true f.1
  have f2 := Nat.le_of_ble_eq_true f.2
  have R := hd.rows h0 h1 hv hb half hc hr' hm (nth T.bi k) f1
  have m0 := (R _ le_rfl).1
  refine (R _ ?_).2 n
  generalize (nthB (d.f * T.g.G) br (nth T.bi k)).m = m at *
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have S0 := hb.S0
  have eS := hb.eS
  generalize SS = N' at f2 eS
  have f3 : ((d.f * T.g.G : ℕ) : ℝ) * (d.f * T.g.G : ℕ) * (N' * N') ≤ (N' * N' + nth T.h k * nth T.h k) * (m * m) := by exact_mod_cast f2
  rw [← eS] at f3
  change _ ≤ 1 + ((nth T.h k : ℝ) / S) ^ 2
  have e : 1 + ((nth T.h k : ℝ) / S) ^ 2 = (S * S + nth T.h k * nth T.h k) / (S * S) := by field_simp
  rw [rr, div_pow, e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [f3]

end AK
