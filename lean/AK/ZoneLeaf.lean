import AK.ZoneOff
import AK.ZoneProb
import AK.FindTie

/-!
# Soundness of the zone leaf

`SB.zone` puts the list in the zone of a kind (`InZone`), for every bias of the box, with room `1 / 2 ^ 40`.
-/

namespace AK

open Finset Real KSums

lemma frc_ex {f : ℕ → Bool} {n : ℕ} (h : frc n f = true) : ∃ m, f m = true := ⟨n, by rwa [frc_eq] at h⟩

/-- There is a gain pattern. -/
lemma zoneI_pos {p₁ p₂ θ lam s w w' r : ℕ} (h : zoneI p₁ p₂ θ lam s w w' r = true) : 0 < w' := by
  unfold zoneI at h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  obtain ⟨_, h⟩ := frc_ex h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  exact blt_lt h.1.1.1.1.2

/-- The zone leaf for the numbers of the pattern sums: `x`, `y` are the bounds used for a weight in the pattern and outside. -/
lemma zone_core {p S : ℝ} {p₁ p₂ : ℕ} (hb : Bias p₁ p₂ p S) (hp : 0 < p) (hp1 : p ≤ 1) {τ : Kind} {s : Bool} {R : ℕ → Bool} (hR : ∀ c ≤ τ.j, R c = true ↔ c ∈ τ.R)
    {w : Fin τ.j → WI} {a : Fin τ.j → ℝ} (hw : ∀ i, 0 ≤ a i ∧ ((w i).lo : ℝ) ≤ a i * S ∧ a i * S ≤ (w i).hi) (hs : ∀ i, (w i).s = s)
    {x y : Fin τ.j → ℕ} (hx : ∀ i, x i = bif s then (w i).lo else (w i).hi) (hy : ∀ i, y i = bif s then (w i).hi else (w i).lo)
    {l q : List ℝ} (hl : l.Perm (List.ofFn (fun i => sg (w i) (a i)) ++ q)) {H θ lam σ r : ℕ} (H0 : 0 < H) (hH : H = ∑ i, (w i).lo) (θ0 : 0 < θ)
    (hθ : (bif s then Nat.ble (θ + p₂) SS else Nat.ble θ p₁) = true)
    (z1 : ∑ A : Finset (Fin τ.j), (bif R #A && !(thOK s p₁ p₂ θ (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i)) then 1 else 0) = 0)
    (z2 : zoneI p₁ p₂ θ lam σ (∑ A : Finset (Fin τ.j), bif R #A then p₂ ^ #A * (SS - p₁) ^ (τ.j - #A) else 0)
      (∑ A : Finset (Fin τ.j), bif !(R #A) && laOK s p₁ p₂ lam (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i) then p₁ ^ #A * (SS - p₂) ^ (τ.j - #A) else 0) r = true)
    (hq : sq2 q * (S * S) * S ≤ σ * (H * H)) : InZone p (1 / S) τ l := by
  have S0 := hb.S0
  have cj : ∀ A : Finset (Fin τ.j), #A ≤ τ.j := fun A => by simpa using card_le_univ A
  have Hr : (H : ℝ) ≤ (∑ i, a i) * S := by rw [hH]; exact lo_sum hw univ
  have Hp : 0 < ∑ i, a i := by
    have : (0 : ℝ) < H := Nat.cast_pos.2 H0
    exact pos_of_mul_pos_left (this.trans_le Hr) S0.le
  have gl := gain_le hb hp.le fun A => !(R #A) && laOK s p₁ p₂ lam (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i)
  have Gne : (univ.filter fun A : Finset (Fin τ.j) => (!(R #A) && laOK s p₁ p₂ lam (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i)) = true).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, patP, sum_empty, zero_mul] at gl
    rw [Nat.le_zero.1 (Nat.cast_le (α := ℝ).1 (gl.trans_eq Nat.cast_zero.symm))] at z2
    exact absurd (zoneI_pos z2) (lt_irrefl 0)
  have ok := zoneI_ok z2 θ0 hb hp (pow_pos S0 τ.j) (prob_nonneg hp.le hp1) (win_le hb hp.le hp1 hR) gl
  refine ⟨fun i => sg (w i) (a i), q, ∑ i, a i, θ / S, lam / S, σ / S, _, hl, Hp, ?_, Gne, fun A hA h => ?_, fun A hA => th_ok hb hw hs hx hy hθ ?_, fun A hA => ?_, ok⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ S0]
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < S * S)
    calc sq2 q * S * (S * S) = sq2 q * (S * S) * S := by ring
      _ ≤ σ * (H * H) := hq
      _ ≤ σ * (((∑ i, a i) * S) * ((∑ i, a i) * S)) := by gcongr
      _ = _ := by ring
  · have k := (mem_filter.1 hA).2
    rw [Bool.and_eq_true, Bool.not_eq_true', (hR _ (cj A)).2 h] at k
    exact absurd k.1 (by simp)
  · have h := sum_eq_zero_iff.1 z1 A (mem_univ A)
    rw [(hR _ (cj A)).2 hA, Bool.true_and] at h
    by_contra k
    rw [Bool.not_eq_true] at k
    rw [k] at h
    simp at h
  · have k := (mem_filter.1 hA).2
    rw [Bool.and_eq_true] at k
    exact la_ok hb hw hs hx hy k.2

/-- **The zone leaf.** -/
lemma zone_ok {C : SB} {p S t : ℝ} {n : ℕ} (hC : C.Ok p S t n) (hp : 0 < p) {T₂ i lam θ r : ℕ} {ws : List WI} (h : C.zone T₂ i lam θ r ws = true) {as l : List ℝ} {b : ℝ} (b0 : 0 ≤ b)
    (hc : Ch S ws as b) (h2 : sq2 l * S ≤ T₂) : ∃ τ ∈ admittedAt p, InZone p (1 / S) τ (sgs ws as ++ l) := by
  have S0 := hC.b.S0
  have eS := hC.b.eS
  unfold SB.zone topS at h
  simp only [frc_eq, Bool.and_eq_true] at h
  obtain ⟨js, us, c1, c2, c3, c4⟩ := takeS_ok (kdS i) (cntS (kdS i) ws - kdJ i) b0 hc
  generalize takeS (kdS i) ws (cntS (kdS i) ws - kdJ i) = JU at h c1 c2 c3 c4
  obtain ⟨J, U⟩ := JU
  dsimp only at h c1 c2 c3 c4
  obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := h
  refine ⟨kd i, kd_mem k1 hC.lt hC.gt, ?_⟩
  have k2 : J.length = (kd i).j := (Nat.eq_of_beq_eq_true k2).trans (kd_j i).symm
  have k3 := blt_lt k3
  have bd := c1.bd b0
  obtain ⟨w, rfl⟩ := ex_ofFn k2
  obtain ⟨a, rfl⟩ := ex_ofFn ((AK.Bd.len bd).trans k2)
  obtain ⟨hw, e⟩ := AK.Bd.ofFn bd
  have hs : ∀ m, (w m).s = kdS i := fun m => c4 _ (List.mem_ofFn.2 ⟨m, rfl⟩)
  rw [e] at c3
  have k6 := Nat.eq_of_beq_eq_true k6
  have ej : kdJ i = (kd i).j := (kd_j i).symm
  have eL : (List.ofFn w).map (fun w => bif kdS i then (w.lo, w.hi) else (w.hi, w.lo)) =
      List.ofFn fun m => ((bif kdS i then (w m).lo else (w m).hi), (bif kdS i then (w m).hi else (w m).lo)) := by
    rw [List.map_ofFn]; congr 1; funext m; cases kdS i <;> rfl
  rw [eL, sumP_ofFn] at k6
  rw [eL, sumP_ofFn, sumP_ofFn, ej] at k7
  have eH : ((List.ofFn w).map WI.lo).sum = ∑ m, (w m).lo := by rw [List.map_ofFn, List.sum_ofFn]; rfl
  have q := sqH_le c2
  refine zone_core hC.b hp (by linarith [hC.half]) (fun c hc => kd_R i (hc.trans_eq (kd_j i))) hw hs (fun _ => rfl) (fun _ => rfl)
    (by rw [← List.append_assoc]; exact c3.append_right l) k3 eH (blt_lt k4) k5 k6 k7 ?_
  generalize ((List.ofFn w).map WI.lo).sum = H at k3 ⊢
  have f : sq2 (sgs U us ++ l) = sq2 (sgs U us) + sq2 l := by simp [sq2]
  have HH : 0 < H * H := Nat.mul_pos k3 k3
  have d := cdiv_real ((T₂ * SS + sqH U) * SS) HH
  rw [div_le_iff₀ (Nat.cast_pos.2 HH), Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ← eS, Nat.cast_mul H H] at d
  refine le_trans ?_ d
  rw [f]
  refine mul_le_mul_of_nonneg_right ?_ S0.le
  have := mul_le_mul_of_nonneg_right h2 S0.le
  linarith

end AK
