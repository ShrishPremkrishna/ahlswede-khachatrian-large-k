import AK.ZoneLeaf
import AK.FindTie

/-!
# Soundness of the search below three blocks

`SB.Good`: the list has probability above the target, or lies in the zone of an admitted family. A closed tree proves this for every
list of its node, for every bias of the box (`SB.run_ok`), and the two first nodes give all lists (`SB.sound_of`).
-/

namespace AK

open Real KSums

noncomputable section

variable {C : SB} {p S t : ℝ} {n : ℕ}

/-- What the search proves for a list. -/
def Fine (p t : ℝ) (l : List ℝ) : Prop := t < pr p l 0 ∨ ∃ τ ∈ admittedAt p, InZone p (1 / (SS : ℕ)) τ l

lemma InZone.perm {κ : ℝ} {τ : Kind} {l l' : List ℝ} (e : l.Perm l') (h : InZone p κ τ l) : InZone p κ τ l' := by
  obtain ⟨a, r, H, θ, lam, s, G, hp, h⟩ := h
  exact ⟨a, r, H, θ, lam, s, G, e.symm.trans hp, h⟩

lemma Fine.perm {l l' : List ℝ} (h : Fine p t l) (e : l.Perm l') : Fine p t l' := by
  rcases h with h | ⟨τ, h1, h2⟩
  · exact Or.inl (by rwa [← pr_perm p e])
  · exact Or.inr ⟨τ, h1, h2.perm e⟩

lemma mean_fine (hC : C.Ok p S t n) {l : List ℝ} {m : ℕ} (hm : C.T < m) (h : (m : ℝ) / 65536 ≤ pr p l 0) : Fine p t l := by
  refine Or.inl (lt_of_lt_of_le ?_ h)
  rw [lt_div_iff₀ (by norm_num)]
  have : (C.T : ℝ) + 1 ≤ m := by exact_mod_cast hm
  linarith [hC.ht]

/-! ### The rule of five -/

lemma five_ok (hC : C.Ok p S t n) (hz : ∀ l : List ℝ, l.length ≤ n → (fld (nth C.W 0) C.g.I₀ : ℝ) / 65536 ≤ pr p l 0) {q₁ q₂ : ℕ} (hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S)
    {L : ℕ → ℕ → ℕ} {l : List ℝ} (hL : LOk L p S l) {ws : List WI} {as : List ℝ} {b : ℝ} (b0 : 0 ≤ b) (hc : Ch S ws as b) (hn : (sgs ws as ++ l).length ≤ n + 1)
    (h : C.five L q₁ q₂ ws = true) : Fine p t (sgs ws as ++ l) := by
  have S0 := hC.b.S0
  unfold SB.five topS at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨js, us, c1, c2, c3, c4⟩ := takeS_ok true (cntS true ws - 5) b0 hc
  generalize takeS true ws (cntS true ws - 5) = JU at h c1 c2 c3 c4
  obtain ⟨J, U⟩ := JU
  dsimp only at h c1 c2 c3 c4
  obtain ⟨⟨k1, k2⟩, k3⟩ := h
  have k1 := hC.lt (Nat.eq_of_beq_eq_true k1)
  have k2 := Nat.eq_of_beq_eq_true k2
  have k3 := blt_lt k3
  have e := ev5_le hb4 hL c2 c4 (c1.bd b0) 0 0 0 0 0 0 0 (by simp) (by simp)
  rw [show ((0 : ℝ) - p * 0) / S = 0 by simp] at e
  rcases J with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨w₄, _ | ⟨w₅, _ | ⟨w₆, J⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at k2 <;> try omega
  rcases js with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, _ | ⟨a₆, js⟩⟩⟩⟩⟩⟩ <;> simp only [Ch] at c1 <;> try tauto
  obtain ⟨d1, -, -, d2, -, -, d3, -, -, d4, -, -, d5, -⟩ := c1
  have es : sgs [w₁, w₂, w₃, w₄, w₅] [a₁, a₂, a₃, a₄, a₅] = [a₁, a₂, a₃, a₄, a₅] := by
    simp only [sgs, sg, c4 _ (List.mem_cons_self), c4 w₂ (by simp), c4 w₃ (by simp), c4 w₄ (by simp), c4 w₅ (by simp), ite_true]
  rw [es] at e c3
  have pm : (sgs ws as ++ l).Perm ([a₁, a₂, a₃, a₄, a₅] ++ (sgs U us ++ l)) := by rw [← List.append_assoc]; exact c3.append_right l
  have hn' : (sgs U us ++ l).length ≤ n := by
    have := pm.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at this hn ⊢; omega
  have five := five_pr hC.p0 k1.le (hz _ hn') (b0.trans d1) d2 d3 d4 d5
  refine Fine.perm (mean_fine hC k3 ?_) pm.symm
  refine le_trans ?_ five
  rw [Nat.cast_add, add_div]
  refine add_le_add e ?_
  have N0 : 0 < SS := by norm_num [SS]
  have eS := hC.b.eS
  have e2 := hb4.q2
  have p0 : (0 : ℝ) ≤ C.p₁ := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ q₂ := Nat.cast_nonneg _
  have lo := hC.b.lo
  have hi : (q₂ : ℝ) ≤ (1 - p) * S := by rw [e2]; linarith [hC.b.hi]
  have W0 : (0 : ℝ) ≤ fld (nth C.W 0) C.g.I₀ := Nat.cast_nonneg _
  generalize fld (nth C.W 0) C.g.I₀ = W at W0 ⊢
  have dv : ((3 * (C.p₁ * C.p₁) * (q₂ * q₂ * q₂) * W / (SS * SS * SS * SS * SS) : ℕ) : ℝ) ≤ 3 * (C.p₁ * C.p₁) * (q₂ * q₂ * q₂) * W / (S * S * S * S * S) := by
    rw [eS]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 3 * (C.p₁ * C.p₁) * (q₂ * q₂ * q₂) * W) (n := SS * SS * SS * SS * SS)
  have pS : 0 ≤ p * S := mul_nonneg hC.p0 S0.le
  have qS : 0 ≤ (1 - p) * S := q0.trans hi
  have k : (3 : ℝ) * (C.p₁ * C.p₁) * (q₂ * q₂ * q₂) * W ≤ 3 * ((p * S) * (p * S)) * (((1 - p) * S) * ((1 - p) * S) * ((1 - p) * S)) * W := by gcongr
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right (dv.trans ?_) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  refine k.trans (le_of_eq (by ring))

/-! ### The leaves -/

/-- The node is proved: for every bias of the box and all lists of at most `n + 1` weights, if the table is valid for `n` weights. -/
def SB.Cl (C : SB) (nd : Nd) : Prop := ∀ p S t n, C.Ok p S t n → 0 < p → NH S (fun _ l => l.length ≤ n + 1 → Fine p t l) [] nd.ws nd.T₁ nd.T₂ nd.c

lemma SB.leaf_ok (hC : C.Ok p S t n) (hp : 0 < p) (h0 : nth C.h 0 = 0) {N : List Nd} (hN : ∀ nd ∈ N, C.Cl nd) {Ks : List PB} (hK : ∀ K ∈ Ks, C.TieOK K) {q₁ q₂ : ℕ}
    (e1 : q₁ = SS - C.p₁) (e2 : q₂ = SS - C.p₂) : (C.leaf N Ks q₁ q₂).Ok S (fun _ l => l.length ≤ n + 1 → Fine p t l) := by
  intro k i j r₂ r₁ ys ws T₁ T₂ c h y hy as b r b0 hc hb hr h1 h2 hn
  have S0 := hC.b.S0
  have p1 : p ≤ 1 := by linarith [hC.half]
  have hb4 : Bias4 C.p₁ C.p₂ q₁ q₂ p S := ⟨hC.b, hC.p0, p1, e1, e2⟩
  have lk : ∀ {f : (ℕ → ℕ → ℕ) → Bool}, (neL ws && parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w => f (lookF C.g w r₂ r₁)) = true →
      ∃ M, LOk M p S r ∧ f M = true ∧ r.length ≤ n := fun {f} h => by
    rw [Bool.and_eq_true, Bool.and_eq_true, frc_eq] at h
    have hn' : r.length ≤ n := by
      rcases ws with _ | ⟨w, ws⟩
      · exact absurd h.1.1 Bool.false_ne_true
      rcases as with _ | ⟨a, as⟩
      · exact hc.elim
      simp only [sgs, List.cons_append, List.length_cons, List.length_append] at hn; omega
    exact ⟨_, lookF_le hC h.1.2 hn' h1 h2 fun v hv => (mul_le_mul_of_nonneg_right (hr v hv) S0.le).trans hb, h.2, hn'⟩
  rcases k with _ | _ | _ | _ | _ | k
  · obtain ⟨M, lk, h, hn'⟩ := lk (f := fun L => pick Ks i fun K => Nat.beq K.u.length K.d && Nat.blt 0 K.D && entB L C.m K.D C.p₁ C.p₂ q₁ q₂ K.u K.b ws [] [] 0 0 0 0) h
    obtain ⟨K, KK, h⟩ := pick_ok h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨k1, k2⟩, k3⟩ := h
    have e := entB_ok hC.eq (blt_lt k2) hb4 lk _ K.b k3 (hc.bd b0) (List.append_nil _).symm (xs := []) (by simp [lin]) (by simp [lin]) 0
    rw [Ms_zero] at e
    simp only [lin, mul_zero, sub_zero] at e
    exact Or.inl ((hK K KK p S t n hC _ r (by rw [List.length_map]; exact Nat.eq_of_beq_eq_true k1) hn').trans_le e)
  · obtain ⟨M, lk, h, -⟩ := lk (f := fun L => Nat.blt C.T (ev L C.p₁ C.p₂ q₁ q₂ ws 0 0 0 0)) h
    have := ev_le hb4 lk (hc.bd b0) 0 0 0 0 0 0 (by simp) (by simp)
    rw [show ((0 : ℝ) - p * 0) / S = 0 by simp] at this
    exact mean_fine hC (blt_lt h) this
  · obtain ⟨M, lk, h, -⟩ := lk (f := fun L => C.five L q₁ q₂ ws) h
    exact five_ok hC (fun l hl => hC.zero h0 hl) hb4 lk b0 hc hn h
  · obtain ⟨nd, hnd, h⟩ := pick_ok (l := N) (k := i) (f := fun n => within ws n.ws && Nat.ble n.T₁ T₁ && Nat.ble T₂ n.T₂ && Nat.ble c n.c) h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := h
    obtain ⟨d1, d2⟩ := within_ok w1 hc
    have w2 : (nd.T₁ : ℝ) ≤ T₁ := Nat.cast_le.2 (Nat.le_of_ble_eq_true w2)
    have w3 : (T₂ : ℝ) ≤ nd.T₂ := Nat.cast_le.2 (Nat.le_of_ble_eq_true w3)
    have w4 : (c : ℝ) ≤ nd.c := Nat.cast_le.2 (Nat.le_of_ble_eq_true w4)
    change Fine p t (sgs ws as ++ r)
    rw [← d2] at hn ⊢
    exact hN nd hnd p S t n hC hp [] trivial as b r b0 d1 (hb.trans w4) hr (w2.trans h1) (h2.trans w3) hn
  · right
    rw [← hC.b.eS]
    exact zone_ok hC hp h b0 hc h2
  · exact absurd h Bool.false_ne_true

/-- **A run of the checker proves its node**, given the nodes and problems it refers to. -/
theorem SB.run_ok {N : List Nd} {Ks : List PB} {a : Tr} {nd : Nd} (h0 : nth C.h 0 = 0) (hN : ∀ n ∈ N, C.Cl n) (hK : ∀ K ∈ Ks, C.TieOK K) (h : C.run N Ks a nd = true) : C.Cl nd := by
  intro p S t n hC hp
  unfold SB.run at h
  rw [SB.eval_eq] at h
  exact Tr.sound hC.b.S0 hC.b.eS (SB.leaf_ok hC hp h0 hN hK rfl rfl) (fun _ _ _ e g hl => (g (e.length_eq.trans_le hl)).perm e) a h

end

end AK
