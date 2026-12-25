import AK.Find
import AK.Tab
import KSums.TieSound

/-!
# Soundness of the search below three blocks: lookups and ties

Most proofs follow `KSums/SearchSound.lean` and `KSums/TieSound.lean`; here every statement is about lists of bounded length, so that induction on the number of
weights can be used.
-/

namespace AK

open Real KSums

noncomputable section

/-- What the table gives for one bias and rests of at most `n` weights. -/
structure SB.Ok (C : SB) (p S t : ℝ) (n : ℕ) : Prop where
  b : Bias C.p₁ C.p₂ p S
  p0 : 0 ≤ p
  half : p ≤ 1 / 2
  hg : C.g.I₀ ≤ C.g.I₁
  hG : 0 < C.g.G
  tab : ∀ j, nth C.W j = 0 ∨ TabVal p C.g n (1 + (nth C.h j / S) ^ 2) (nth C.W j)
  ht : t * 65536 < C.T + 1
  lt : C.m = 0 → p < 2 / 5
  eq : C.m = 1 → p = 2 / 5
  gt : C.m = 2 → 2 / 5 < p

variable {C : SB} {p S t : ℝ} {n : ℕ}

lemma look_le {n : ℕ} (hC : C.Ok p S t n) {j T₁ T₂ c r₂ r₁ : ℕ} (hp : parOK (nth C.h j) T₁ T₂ c r₂ r₁ = true) {r : List ℝ} (hn : r.length ≤ n) (h1 : (T₁ : ℝ) ≤ sq2 r * S)
    (h2 : sq2 r * S ≤ T₂) (hc : ∀ v ∈ r, |v| * S ≤ c) : LOk (look C.g (nth C.W j) r₂ r₁) p S r := by
  have S0 := hC.b.S0
  have eS := hC.b.eS
  have p1 : p ≤ 1 := by linarith [hC.half]
  have G0 : (0 : ℝ) < C.g.G := by exact_mod_cast hC.hG
  intro P M z hz
  rcases hC.tab j with hW | hW
  · have : look C.g (nth C.W j) r₂ r₁ P M = 0 := by
      rw [hW, look_eq, bif_ble, bif_beq, up_eq, dn_eq]; simp only [fld_zero]; split_ifs <;> rfl
    rw [this]; simpa using pr_nonneg hC.p0 p1 r z
  unfold parOK at hp
  rw [frc_eq, frc_eq, bif_ble] at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hp
  obtain ⟨⟨a1, a2⟩, a3⟩ := hp
  have a2 := Nat.le_of_ble_eq_true a2
  have a1 := a1.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
  have a3 := a3.imp Nat.eq_of_beq_eq_true Nat.le_of_ble_eq_true
  have e2 : S * S * (S * S * S) = 2 ^ 80 * (S * S * S) := by rw [show S * S = 2 ^ 80 from hC.b.S2]
  have e120 : S * S * S = 2 ^ 120 := by rw [eS]; norm_num [SS]
  generalize SS = N at a1 a2 a3 eS
  have a2' : (r₂ : ℝ) * r₂ * T₂ ≤ S * S * S := by rw [eS]; exact_mod_cast a2
  have a3' : r₁ = 0 ∨ S * S * S ≤ (r₁ : ℝ) * r₁ * T₁ := by rw [eS]; exact a3.imp id fun h => by exact_mod_cast h
  have a1' : nth C.h j = 0 ∨ ((if c * c ≤ T₂ * N then c * c else T₂ * N : ℕ) : ℝ) * (S * S + nth C.h j * nth C.h j) ≤ T₁ * (S * S * S) := by
    rw [eS]; exact a1.imp id fun h => by exact_mod_cast h
  rcases (sq2_nonneg r).eq_or_lt with hs | hs
  · -- a list of zeros
    have z0 : ∀ w ∈ r, w = 0 := fun w hw => eq_zero_of_sq2 hs.symm hw
    rw [look_eq, bif_ble, bif_beq]
    split_ifs with b1 b2
    · have z1 : 0 ≤ z := by
        have : (M : ℝ) ≤ P := by exact_mod_cast b1
        have : 0 ≤ z * (S * S) := by linarith
        exact nonneg_of_mul_nonneg_left this (by positivity)
      rw [pr_zeros p z0, ind, ite_eq_left (show z ∈ Set.Ici (0 : ℝ) from z1), up_eq]
      have := fld_lt (nth C.W j) (if C.g.I₀ + Nat.mul (Nat.mul (Nat.sub P M) r₂) C.g.G >>> 120 ≤ C.g.I₁ then
        C.g.I₀ + Nat.mul (Nat.mul (Nat.sub P M) r₂) C.g.G >>> 120 else C.g.I₁)
      rw [div_le_one (by norm_num)]; exact_mod_cast this.le
    · simpa using pr_nonneg hC.p0 p1 r z
    · exfalso
      rcases a3' with h | h
      · exact b2 h
      · rw [← hs, zero_mul] at h1
        have T0 : (T₁ : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg _)
        rw [T0, mul_zero] at h
        have : 0 < S * S * S := by positivity
        linarith
  · set ρ := √(sq2 r) with hρ
    have ρ0 : 0 < ρ := sqrt_pos.2 hs
    have ρ2 : ρ ^ 2 = sq2 r := sq_sqrt hs.le
    rw [pr_scaled p ρ0]
    have R : RowVal C.g (nth C.W j) (pr p (r.map (ρ⁻¹ * ·))) := by
      refine hW _ (by rw [List.length_map]; exact hn) ?_ ?_
      · rw [sq2_smul, ← ρ2]; field_simp
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        have e : (ρ⁻¹ * u) ^ 2 * (1 + (nth C.h j / S) ^ 2) = u ^ 2 * (S * S + nth C.h j * nth C.h j) / (sq2 r * (S * S)) := by
          rw [← ρ2]; field_simp
        rw [e, div_le_one (by positivity)]
        rcases a1' with h | h
        · rw [h]; push_cast; rw [mul_zero, add_zero]; exact mul_le_mul_of_nonneg_right (sq_le_sq2 hu) (by positivity)
        · have cu := hc u hu
          have c2 : u ^ 2 * (S * S) ≤ ((if c * c ≤ T₂ * N then c * c else T₂ * N : ℕ) : ℝ) := by
            split_ifs
            · have := mul_self_le_mul_self (by positivity) cu
              rw [Nat.cast_mul]
              calc u ^ 2 * (S * S) = |u| * S * (|u| * S) := by rw [← sq_abs]; ring
                _ ≤ _ := this
            · rw [Nat.cast_mul, ← eS]
              have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (sq_le_sq2 hu) S0.le).trans h2) S0.le
              linarith
          have k : u ^ 2 * (S * S + nth C.h j * nth C.h j) * (S * S) ≤ sq2 r * (S * S) * (S * S) := by
            calc _ = u ^ 2 * (S * S) * (S * S + nth C.h j * nth C.h j) := by ring
              _ ≤ ((if c * c ≤ T₂ * N then c * c else T₂ * N : ℕ) : ℝ) * (S * S + nth C.h j * nth C.h j) := by gcongr
              _ ≤ T₁ * (S * S * S) := h
              _ ≤ sq2 r * S * (S * S * S) := by gcongr
              _ = _ := by ring
          exact le_of_mul_le_mul_right k (by positivity)
    have f0 : ∀ z, 0 ≤ pr p (r.map (ρ⁻¹ * ·)) z := pr_nonneg hC.p0 p1 _
    have r2ρ : (r₂ : ℝ) * ρ ≤ S := by
      refine (abs_le_of_sq_le_sq' ?_ S0.le).2
      refine le_of_mul_le_mul_right ?_ S0
      calc ((r₂ : ℝ) * ρ) ^ 2 * S = r₂ * r₂ * (sq2 r * S) := by rw [← ρ2]; ring
        _ ≤ r₂ * r₂ * T₂ := by gcongr
        _ ≤ _ := by linarith
    rw [look_eq, bif_ble, bif_beq]
    split_ifs with b1 b2
    · refine up_le R ?_
      have b1' : (0 : ℝ) ≤ (P : ℝ) - M := by have : (M : ℝ) ≤ P := by exact_mod_cast b1
                                             linarith
      change ((((P - M) * r₂ * C.g.G : ℕ)) : ℝ) / 2 ^ 120 ≤ _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub b1, ← e120, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ρ0]
      calc ((P : ℝ) - M) * r₂ * C.g.G * ρ = (P - M) * (r₂ * ρ) * C.g.G := by ring
        _ ≤ (P - M) * S * C.g.G := by gcongr
        _ ≤ z * S * S * S * C.g.G := by gcongr
        _ = _ := by ring
    · simpa using f0 _
    · refine dn_le R hC.hg f0 ?_
      have b3 := (not_le.1 b1).le
      have b1' : (0 : ℝ) ≤ (M : ℝ) - P := by have : (P : ℝ) ≤ M := by exact_mod_cast b3
                                             linarith
      have r1ρ : S ≤ (r₁ : ℝ) * ρ := by
        refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        refine le_of_mul_le_mul_right ?_ S0
        calc S ^ 2 * S ≤ r₁ * r₁ * T₁ := by have := a3'.resolve_left b2; linarith
          _ ≤ r₁ * r₁ * (sq2 r * S) := by gcongr
          _ = _ := by rw [← ρ2]; ring
      change -((((M - P) * r₁ * C.g.G : ℕ) : ℝ) / 2 ^ 120) ≤ _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub b3, ← e120, ← neg_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ρ0]
      have : ((M : ℝ) - P) * S * C.g.G ≤ (M - P) * (r₁ * ρ) * C.g.G := by gcongr
      have u : -(z * S * S) * S * C.g.G ≤ ((M : ℝ) - P) * S * C.g.G := by gcongr; linarith
      linarith

lemma farV_le (z : ℕ) : (farV z : ℝ) / 65536 ≤ 1 - 1 / (4 * z + 1) := by
  have h : (farV z : ℝ) * (4 * z + 1) ≤ 65536 * (4 * z) := by
    have e : farV z = 65536 - (65536 + 4 * z) / (4 * z + 1) := rfl
    have k : 65536 < ((65536 + 4 * z) / (4 * z + 1) + 1) * (4 * z + 1) - 4 * z := by
      have := Nat.lt_div_mul_add (a := 65536 + 4 * z) (b := 4 * z + 1) (by omega)
      rw [add_mul]; omega
    have k2 : 65536 ≤ (65536 + 4 * z) / (4 * z + 1) * (4 * z + 1) := by rw [add_mul] at k; omega
    have : farV z * (4 * z + 1) ≤ 65536 * (4 * z) := by
      rw [e, Nat.sub_mul]; omega
    exact_mod_cast this
  have d0 : (0 : ℝ) < 4 * z + 1 := by positivity
  rw [div_le_iff₀ (by norm_num), one_sub_div d0.ne', div_mul_eq_mul_div, le_div_iff₀ d0]
  linarith

lemma cant_far {p z : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hz : 0 < z) {r : List ℝ} {j : ℕ} (h : (j : ℝ) ^ 2 * sq2 r ≤ z ^ 2) :
    1 - 1 / (4 * ((j * j : ℕ) : ℝ) + 1) ≤ pr p r z := by
  refine le_trans ?_ (cantelli h0 h1 hz r)
  have s0 := sq2_nonneg r
  have v0 : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
  have v1 : 4 * (p * (1 - p)) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have d0 : (0 : ℝ) < 4 * ((j * j : ℕ) : ℝ) + 1 := by positivity
  rw [one_sub_div d0.ne', div_le_div_iff₀ d0 (by positivity)]
  push_cast
  have : 4 * (p * (1 - p)) * ((j : ℝ) ^ 2 * sq2 r) ≤ 1 * z ^ 2 := by gcongr
  nlinarith

/-- `lookF` is `look`, or a Cantelli bound. -/
lemma lookF_cases (g : Grid) (hg : g.I₀ ≤ g.I₁) (w r₂ r₁ P M : ℕ) : lookF g w r₂ r₁ P M = look g w r₂ r₁ P M ∨
    ∃ j : ℕ, M < P ∧ j * g.G * 2 ^ 120 ≤ (P - M) * r₂ * g.G ∧ lookF g w r₂ r₁ P M = farV (j * j) := by
  unfold lookF look
  by_cases h : M ≤ P
  · simp only [bif_ble, ite_eq_left h, frc_eq]
    split_ifs with h1 h2
    · exact Or.inl rfl
    · refine Or.inr ⟨_, ?_, ?_, rfl⟩
      · by_contra k
        have : P - M = 0 := by omega
        have h1 : ¬ g.I₀ + ((P - M) * r₂ * g.G) >>> 120 ≤ g.I₁ := h1
        rw [this] at h1; simp at h1; omega
      · change (g.I₀ + ((P - M) * r₂ * g.G) >>> 120 - g.I₀) / g.G * g.G * 2 ^ 120 ≤ _
        rw [Nat.add_sub_cancel_left, Nat.shiftRight_eq_div_pow]
        exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
    · exact Or.inl rfl
  · left; simp only [bif_ble, ite_eq_right h]

lemma lookF_le (hC : C.Ok p S t n) {j T₁ T₂ c r₂ r₁ : ℕ} (hp : parOK (nth C.h j) T₁ T₂ c r₂ r₁ = true) {r : List ℝ} (hn : r.length ≤ n) (h1 : (T₁ : ℝ) ≤ sq2 r * S)
    (h2 : sq2 r * S ≤ T₂) (hc : ∀ v ∈ r, |v| * S ≤ c) : LOk (lookF C.g (nth C.W j) r₂ r₁) p S r := by
  intro P M z hz
  rcases lookF_cases C.g hC.hg (nth C.W j) r₂ r₁ P M with e | ⟨k, k1, k2, e⟩
  · rw [e]; exact look_le hC hp hn h1 h2 hc P M z hz
  rw [e]
  have S0 := hC.b.S0
  have eS := hC.b.eS
  have G0 : 0 < C.g.G := hC.hG
  have k2 : k * 2 ^ 120 ≤ (P - M) * r₂ := by
    refine Nat.le_of_mul_le_mul_right ?_ G0
    calc k * 2 ^ 120 * C.g.G = k * C.g.G * 2 ^ 120 := by ring
      _ ≤ _ := k2
  have e120 : S * S * S = 2 ^ 120 := by rw [eS]; norm_num [SS]
  have k2 : (k : ℝ) * (S * S * S) ≤ (P - M) * r₂ := by rw [e120, ← Nat.cast_sub k1.le]; exact_mod_cast k2
  have k1 : (M : ℝ) < P := by exact_mod_cast k1
  have z0 : 0 < z := by
    have : 0 < z * (S * S) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  refine (farV_le _).trans (cant_far hC.p0 (by linarith [hC.half]) z0 ?_)
  unfold parOK at hp
  rw [frc_eq, frc_eq, bif_ble] at hp
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hp
  have a2 := Nat.le_of_ble_eq_true hp.1.2
  generalize SS = N at a2 eS
  have a2 : (r₂ : ℝ) * r₂ * T₂ ≤ S * S * S := by rw [eS]; exact_mod_cast a2
  have s0 := sq2_nonneg r
  have a3 : (r₂ : ℝ) ^ 2 * sq2 r ≤ S ^ 2 := by
    refine le_of_mul_le_mul_right ?_ S0
    calc (r₂ : ℝ) ^ 2 * sq2 r * S = r₂ * r₂ * (sq2 r * S) := by ring
      _ ≤ r₂ * r₂ * T₂ := by gcongr
      _ ≤ _ := by linarith
  have k3 : (k : ℝ) * S ≤ z * r₂ := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S * S)
    calc (k : ℝ) * S * (S * S) = k * (S * S * S) := by ring
      _ ≤ (P - M) * r₂ := k2
      _ ≤ z * S * S * r₂ := by gcongr
      _ = _ := by ring
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S ^ 2)
  calc (k : ℝ) ^ 2 * sq2 r * S ^ 2 = (k * S) ^ 2 * sq2 r := by ring
    _ ≤ (z * r₂) ^ 2 * sq2 r := by gcongr
    _ = z ^ 2 * (r₂ ^ 2 * sq2 r) := by ring
    _ ≤ _ := by gcongr

/-- Row 0 at offset 0. -/
lemma SB.Ok.zero (hC : C.Ok p S t n) (h0 : nth C.h 0 = 0) {l : List ℝ} (hl : l.length ≤ n) : (fld (nth C.W 0) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0 := by
  have p1 : p ≤ 1 := by linarith [hC.half]
  rcases hC.tab 0 with hW | hW
  · rw [hW, fld_zero]; simpa using pr_nonneg hC.p0 p1 l 0
  rcases (sq2_nonneg l).eq_or_lt with hs | hs
  · rw [pr_zeros p (fun w hw => eq_zero_of_sq2 hs.symm hw), ind, ite_eq_left (Set.mem_Ici.2 (le_refl (0 : ℝ))), div_le_one (by norm_num)]
    exact_mod_cast (fld_lt _ _).le
  · have ρ0 : 0 < √(sq2 l) := sqrt_pos.2 hs
    have ρ2 : √(sq2 l) ^ 2 = sq2 l := sq_sqrt hs.le
    generalize √(sq2 l) = ρ at ρ0 ρ2
    rw [pr_scaled p ρ0, zero_div]
    refine hW _ (by rw [List.length_map]; exact hl) (by rw [sq2_smul, ← ρ2]; field_simp) (fun v hv => ?_) _ hC.hg 0 (by simp)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := sq_le_sq2 hu
    rw [h0, mul_pow, mul_assoc, inv_pow, inv_mul_le_iff₀ (by positivity), ρ2]; simpa using this

/-! ### Ties -/

lemma fv_combD (p : ℝ) (x : List ℝ) (D : ℕ) : ∀ (f : List Co) (u : List (List ℤ)),
    fv p f (u.map (lin · x / D)) = (lin (comb Co.g f u) x - p * lin (comb Co.sg f u) x) / D := by
  intro f u
  rw [← fv_comb, div_eq_inv_mul, ← fv_smul, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp]; rw [div_eq_inv_mul]

lemma lin_nil (x : List ℝ) : lin [] x = 0 := by cases x <;> rfl

lemma idOK_ok {m D : ℕ} (hm : m = 1 → p = 2 / 5) {g s x s' : List ℤ} (h : idOK m D g s x s' = true) (v : List ℝ) :
    lin g v - p * lin s v = D * (lin x v - p * lin s' v) := by
  unfold idOK at h
  rw [bif_beq] at h
  split_ifs at h with e
  · have k := lin_eqP v h
    simp only [lin_axpy, lin_nil] at k
    push_cast at k
    rw [hm e]; linarith
  · rw [Bool.and_eq_true] at h
    have k1 := lin_eqP v h.1
    have k2 := lin_eqP v h.2
    simp only [lin_axpy, lin_nil, Int.cast_natCast] at k1 k2
    rw [k1, k2]; ring

/-- The claim of a problem for the variables `y` and the rest `l`. -/
def PB.Good (K : PB) (p t : ℝ) : Goal := fun y l => t < K.b.F p (fun f => pr p l (fv p f y)) 0

/-- The problem is proved: for every bias of the box, all variables and all rests of at most `n` weights, if the table is valid for `n` weights. -/
def SB.TieOK (C : SB) (K : PB) : Prop := ∀ p S t n, C.Ok p S t n → ∀ y l, y.length = K.d → l.length ≤ n → K.Good p t y l

lemma PB.win_ok (hC : C.Ok p S t n) {K : PB} {X : List Co → ℕ} {y l : List ℝ} {q₁ q₂ : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂)
    (h : K.win C.T (mixi C.p₁ C.p₂ q₁ q₂) X = true) (hX : ∀ f, (X f : ℝ) / 65536 ≤ pr p l (fv p f y)) : K.Good p t y l := by
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, by linarith [hC.half], e1, e2⟩
  have k := V_le (p := p) (m := mixi C.p₁ C.p₂ q₁ q₂) (fun a b => mixi_le hb4 a b) hX K.b
  have h : C.T < K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X 0 := blt_lt h
  refine lt_of_lt_of_le ?_ (k 0)
  rw [lt_div_iff₀ (by norm_num)]
  have : (C.T : ℝ) + 1 ≤ K.b.V (mixi C.p₁ C.p₂ q₁ q₂) X 0 := by exact_mod_cast h
  linarith [hC.ht]

lemma entB_ok {l : ℕ → ℕ → ℕ} {m D p₁ p₂ q₁ q₂ : ℕ} (hm : m = 1 → p = 2 / 5) (D0 : 0 < D) (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hl : LOk l p S r) {u : List (List ℤ)} (full : List ℝ) (b : Bs) :
    ∀ {ws : List WI} {as xs : List ℝ} {x s : List ℤ} {P M P' M' : ℕ}, entB l m D p₁ p₂ q₁ q₂ u b ws x s P M P' M' = true → Bd S ws as →
      full = (sgs ws as).reverse ++ xs → (P : ℝ) - M ≤ lin x xs * S * S - p₁ * (lin s xs * S) → (P' : ℝ) - M' ≤ lin x xs * S * S - p₂ * (lin s xs * S) →
      ∀ i, b.F p (fun f => pr p r (fv p f (u.map (lin · full / D)))) i ≤ Ms p r (sgs ws as) i (lin x xs - p * lin s xs) := by
  have S0 := hb.b.S0
  induction b with
  | val v =>
    intro ws as xs x s P M P' M' h hc ef h1 h2 i
    cases ws with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      have h : (v : ℝ) ≤ ev l p₁ p₂ q₁ q₂ [] P M P' M' := by exact_mod_cast Nat.le_of_ble_eq_true h
      have k := ev_le hb hl (ws := []) (as := []) trivial P M P' M' _ _ h1 h2
      rw [show (lin x xs * S - p * (lin s xs * S)) / S = lin x xs - p * lin s xs by field_simp] at k
      have e : sgs [] as = [] := by cases as <;> rfl
      rw [e]
      change (v : ℝ) / 65536 ≤ pr p r _
      refine le_trans ?_ k
      gcongr
  | act f =>
    intro ws as xs x s P M P' M' h hc ef h1 h2 i
    cases ws with
    | cons => exact absurd h Bool.false_ne_true
    | nil =>
      have h : (Nat.beq f.length u.length && idOK m D (comb Co.g f u) (comb Co.sg f u) x s) = true := h
      simp only [Bool.and_eq_true] at h
      have e : sgs [] as = [] := by cases as <;> rfl
      rw [e] at ef ⊢
      change pr p r _ ≤ pr p r _
      rw [ef, List.reverse_nil, List.nil_append, fv_combD, idOK_ok hm h.2 xs, mul_div_cancel_left₀ _ (by exact_mod_cast D0.ne')]
  | nd bl br il ir =>
    intro ws as xs x s P M P' M' h hc ef h1 h2 i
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
        -- the two halves
        have two : (∀ i, bl.F p (fun f => pr p r (fv p f (u.map (lin · full / D)))) i ≤ Ms p r (sgs ws as) i (lin x xs - p * lin s xs - p * sg w a)) ∧
            ∀ i, br.F p (fun f => pr p r (fv p f (u.map (lin · full / D)))) i ≤ Ms p r (sgs ws as) i (lin x xs - p * lin s xs + (1 - p) * sg w a) := by
          have z0 : lin (0 :: x) (sg w a :: xs) - p * lin (1 :: s) (sg w a :: xs) = lin x xs - p * lin s xs - p * sg w a := by
            simp only [lin]; push_cast; ring
          have z1 : lin (1 :: x) (sg w a :: xs) - p * lin (1 :: s) (sg w a :: xs) = lin x xs - p * lin s xs + (1 - p) * sg w a := by
            simp only [lin]; push_cast; ring
          rw [← z0, ← z1]
          obtain ⟨sw, lo, hi⟩ := w
          cases sw
          · have h : ((frc (P + p₁ * lo) fun P => frc (P' + p₂ * lo) fun P' => entB l m D p₁ p₂ q₁ q₂ u bl ws (0 :: x) (1 :: s) P M P' M') &&
              frc (M + q₁ * hi) fun M => frc (M' + q₂ * hi) fun M' => entB l m D p₁ p₂ q₁ q₂ u br ws (1 :: x) (1 :: s) P M P' M') = true := h
            simp only [frc_eq, Bool.and_eq_true] at h
            have e : sg ⟨false, lo, hi⟩ a = -a := by simp [sg]
            rw [e] at ef' ⊢
            dsimp only at *
            constructor
            · refine il h.1 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> linarith
            · refine ir h.2 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> (first | rw [e1] | rw [e2]) <;> linarith
          · have h : ((frc (M + p₁ * hi) fun M => frc (M' + p₂ * hi) fun M' => entB l m D p₁ p₂ q₁ q₂ u bl ws (0 :: x) (1 :: s) P M P' M') &&
              frc (P + q₁ * lo) fun P => frc (P' + q₂ * lo) fun P' => entB l m D p₁ p₂ q₁ q₂ u br ws (1 :: x) (1 :: s) P M P' M') = true := h
            simp only [frc_eq, Bool.and_eq_true] at h
            have e : sg ⟨true, lo, hi⟩ a = a := by simp [sg]
            rw [e] at ef' ⊢
            dsimp only at *
            constructor
            · refine il h.1 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> linarith
            · refine ir h.2 c3 ef' ?_ ?_ <;> simp only [lin] <;> push_cast <;> (first | rw [e1] | rw [e2]) <;> linarith
        have q0 : 0 ≤ 1 - p := by linarith [hb.h1]
        rcases i with _ | _ | i
        · exact add_le_add (mul_le_mul_of_nonneg_left (two.1 0) q0) (mul_le_mul_of_nonneg_left (two.2 0) hb.h0)
        · exact two.2 0
        · exact add_le_add (mul_le_mul_of_nonneg_left (two.1 (i + 1)) q0) (mul_le_mul_of_nonneg_left (two.2 (i + 1)) hb.h0)

lemma entKB_ok {l : ℕ → ℕ → ℕ} {m D p₁ p₂ q₁ q₂ : ℕ} (hm : m = 1 → p = 2 / 5) (D0 : 0 < D) (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hl : LOk l p S r) {u : List (List ℤ)} {ys ws : List WI}
    {y as : List ℝ} (hy : By S ys y) (hw : Bd S ws as) (b : Bs) : ∀ {b' : Bs} {pos : List Bool},
      entK (fun b' x s => entB l m D p₁ p₂ q₁ q₂ u b' ws x s) (fun f k => dotB p₁ p₂ q₁ q₂ k f ys 0 0 0 0) b b' pos = true → ∀ i ≤ pos.length,
        b'.F p (fun f => pr p r (fv p f (u.map (lin · ((sgs ws as).reverse ++ y) / D)))) i ≤ b.F p (fun f => pr p (sgs ws as ++ r) (fv p f y)) i := by
  have S0 := hb.b.S0
  induction b with
  | val v =>
    intro b' pos h i hi
    cases b' with
    | val v' =>
      have h : (pos.isEmpty && Nat.ble v' v) = true := h
      rw [Bool.and_eq_true] at h
      have : (v' : ℝ) ≤ v := by exact_mod_cast Nat.le_of_ble_eq_true h.2
      change (v' : ℝ) / 65536 ≤ (v : ℝ) / 65536
      gcongr
    | act => have h : (pos.isEmpty && false) = true := h; simp at h
    | nd => have h : (pos.isEmpty && false) = true := h; simp at h
  | act f =>
    intro b' pos h i hi
    have h : (pos.isEmpty && dotB p₁ p₂ q₁ q₂ (entB l m D p₁ p₂ q₁ q₂ u b' ws (f.map Co.g) (f.map Co.sg)) f ys 0 0 0 0) = true := h
    rw [Bool.and_eq_true] at h
    have e : pos = [] := List.isEmpty_iff.1 h.1
    rw [e] at hi
    have hi : i = 0 := Nat.le_zero.1 hi
    subst hi
    obtain ⟨P, M, P', M', g, g1, g2⟩ := dotB_ok hb f (α := 0) (β := 0) hy (by simp) (by simp) h.2
    have k := entB_ok hm D0 hb hl _ b' g hw rfl (by linarith) (by linarith) 0
    rw [Ms_zero, ← fv_lin] at k
    exact k
  | nd bl br il ir =>
    intro b' pos h i hi
    cases b' with
    | val => exact absurd h Bool.false_ne_true
    | act => exact absurd h Bool.false_ne_true
    | nd l' r' =>
      have h := (Bool.and_eq_true _ _).mp h
      have q0 : 0 ≤ 1 - p := by linarith [hb.h1]
      rcases i with _ | _ | i
      · exact add_le_add (mul_le_mul_of_nonneg_left (il h.1 0 (Nat.zero_le _)) q0) (mul_le_mul_of_nonneg_left (ir h.2 0 (Nat.zero_le _)) hb.h0)
      · exact ir h.2 0 (Nat.zero_le _)
      · have hi : i + 1 ≤ pos.tail.length := by rw [List.length_tail]; omega
        exact add_le_add (mul_le_mul_of_nonneg_left (il h.1 (i + 1) hi) q0) (mul_le_mul_of_nonneg_left (ir h.2 (i + 1) hi) hb.h0)

lemma PB.leaf_ok (hC : C.Ok p S t n) (K : PB) {Ks : List PB} (hK : ∀ K ∈ Ks, C.TieOK K) {q₁ q₂ : ℕ} (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂) :
    (K.leaf C Ks q₁ q₂).Ok S (fun y l => l.length ≤ n → K.Good p t y l) := by
  intro k i j r₂ r₁ ys ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2 hn
  have S0 := hC.b.S0
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, by linarith [hC.half], e1, e2⟩
  have hn' : r.length ≤ n := by rw [List.length_append] at hn; omega
  unfold PB.leaf at h
  rw [Bool.and_eq_true, frc_eq] at h
  have lk := lookF_le hC h.1 hn' h1 h2 fun v hv => (mul_le_mul_of_nonneg_right (hr v hv) S0.le).trans hb
  have h := h.2
  cases k with
  | zero =>
    obtain ⟨K', KK, h⟩ := pick_ok h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    have e := entKB_ok hC.eq (blt_lt k2) hb4 lk hy (hc.bd b0) K.b k3
    exact (hK K' KK p S t n hC _ r (by rw [List.length_map]; exact Nat.eq_of_beq_eq_true k1) hn').trans_le (e 0 (Nat.zero_le _))
  | succ k =>
    refine PB.win_ok hC e1 e2 h fun f => ?_
    have := dotV_le hb4 (ev_le hb4 lk (hc.bd b0)) f (P := 0) (M := 0) (P' := 0) (M' := 0) (α := 0) (β := 0) hy (by simp) (by simp)
    simpa using this

lemma PB.Good.of_smul {K : PB} {c : ℝ} (hc : 0 < c) {y l : List ℝ} (h : K.Good p t (y.map (c * ·)) (l.map (c * ·))) : K.Good p t y l := by
  unfold PB.Good at h ⊢
  simpa only [fv_smul, pr_smul p hc] using h

lemma SB.eval_eq (C : SB) (k : SB → ℕ → ℕ → Bool) : C.eval k = k C (SS - C.p₁) (SS - C.p₂) := by unfold SB.eval; simp only [frc_eq]; rfl

/-- **A run of the checker proves the problem**, given its inner problems. -/
theorem PB.run_ok {K : PB} {Ks : List PB} {a : Tr} {fs : List (Tr × Tr)} (h0 : nth C.h 0 = 0) (hK : ∀ K ∈ Ks, C.TieOK K)
    (h : K.run C Ks a fs = true) : C.TieOK K := by
  intro p S t n hC y l hy hl
  have S0 := hC.b.S0
  have eS := hC.b.eS
  unfold PB.run at h
  rw [SB.eval_eq, frc_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := allBelow_iff.1 h3
  have lf := PB.leaf_ok hC K hK (q₁ := SS - C.p₁) (q₂ := SS - C.p₂) rfl rfl
  have hp : ∀ (y l l' : List ℝ), l.Perm l' → (l.length ≤ n → K.Good p t y l) → l'.length ≤ n → K.Good p t y l' := fun y l l' e g hl => by
    have g := g (e.length_eq.trans_le hl)
    unfold PB.Good at g ⊢; simpa only [pr_perm p e] using g
  by_cases y0 : ∀ v ∈ y, v = 0
  · refine PB.win_ok hC rfl rfl h1 fun f => ?_
    have : ∀ (f : List Co) (y : List ℝ), (∀ v ∈ y, v = 0) → fv p f y = 0 := by
      intro f
      induction f with
      | nil => intro y _; cases y <;> rfl
      | cons c f ih =>
        intro y h
        cases y with
        | nil => rfl
        | cons a y => simp only [fv, h a List.mem_cons_self, ih y fun v hv => h v (List.mem_cons_of_mem _ hv), mul_zero, add_zero]
    rw [this f y y0]; exact hC.zero h0 hl
  push Not at y0
  obtain ⟨v₀, hv₀, v0⟩ := y0
  obtain ⟨v, y', hp', hm⟩ := exists_max_abs (List.ne_nil_of_mem hv₀)
  have vy : v ∈ y := hp'.symm.subset List.mem_cons_self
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
    refine PB.Good.of_smul c0 ?_
    have cb : By S (cube K.d) (y.map (ρ⁻¹ * ·)) := by
      have := By.cube S0 eS (y := y.map (ρ⁻¹ * ·)) fun w hw => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        rw [abs_mul, abs_of_pos c0, inv_mul_le_iff₀ ρ0]; linarith [hm x hx]
      rwa [List.length_map, hy] at this
    exact Tr.sound S0 eS lf hp a h2 _ cb [] 1 _ zero_le_one (le_refl (1 : ℝ)) (by rw [one_mul, eS]) (cap zero_le_one (by rw [n1]; norm_num))
      (by rw [sq2_smul, n1, one_mul, eS]) (by rw [sq2_smul, n1, one_mul, eS]) (by simpa [sgs] using hl)
  · have big := not_le.1 big
    have c0 := inv_pos.2 vp
    have s2 : |v|⁻¹ ^ 2 * sq2 l ≤ (1 / 8) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) big.le 2
      rw [mul_pow, sq_sqrt (sq2_nonneg l)] at this
      rw [inv_pow, inv_mul_le_iff₀ (by positivity)]; linarith
    refine PB.Good.of_smul c0 ?_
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
    · exact Tr.sound S0 eS lf hp f.1 h3.1 _ B [] (1 / 8) _ (by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num) e8 (cap (by norm_num) s2) t1 t2 (by simpa [sgs] using hl)
    · exact Tr.sound S0 eS lf hp f.2 h3.2 _ B [] (1 / 8) _ (by norm_num) (show (1 / 8 : ℝ) ≤ 1 by norm_num) e8 (cap (by norm_num) s2) t1 t2 (by simpa [sgs] using hl)

end

end AK
