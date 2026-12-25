import AK.Find
import KSums.SearchSound

/-!
# The rule of five

Among the ten pairs of five positive weights at least three have offset `≥ 0`, when `p ≤ 2/5`: then the sum of the pair is at least `2/5` of the whole sum.
So these outcomes together contribute at least `3 p ^ 2 (1 - p) ^ 3` times a bound for all shorter lists at offset 0, although no single pair can be known to win.
-/

namespace AK

open Real KSums

noncomputable section

/-- The ten pairs of five positive weights, the smallest first. -/
lemma five_pairs {p W a b c d e : ℝ} {r : List ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 2 / 5) (hW : W ≤ pr p r 0) (a0 : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    {f : ℝ → ℝ} (hf : ∀ x, f x = pr p r (x - p * (a + b + c + d + e))) :
    3 * W ≤ f (a + b) + f (a + c) + f (a + d) + f (a + e) + f (b + c) + f (b + d) + f (b + e) + f (c + d) + f (c + e) + f (d + e) := by
  have p1 : p ≤ 1 := by linarith
  have n : ∀ x, 0 ≤ f x := fun x => by rw [hf]; exact pr_nonneg h0 p1 r _
  have H : p * (a + b + c + d + e) ≤ 2 / 5 * (a + b + c + d + e) := by gcongr; linarith
  have w : ∀ x, 2 / 5 * (a + b + c + d + e) ≤ x → W ≤ f x := fun x hx => by
    rw [hf]; exact hW.trans (pr_mono h0 p1 r (by linarith))
  have := n (a + b)
  have := n (a + c)
  have := n (a + d)
  have := n (a + e)
  have := n (b + c)
  have := n (b + d)
  have := n (b + e)
  have := n (c + d)
  have := n (c + e)
  have := n (d + e)
  rcases le_total (2 / 5 * (a + b + c + d + e)) (a + e) with h | h
  · linarith [w (b + e) (by linarith), w (c + e) (by linarith), w (d + e) (by linarith)]
  · linarith [w (c + d) (by linarith), w (c + e) (by linarith), w (d + e) (by linarith)]

/-- The mean over the outcomes of the weights `J`, without the outcomes with two successes in all. -/
def F5 (p : ℝ) (r : List ℝ) : List ℝ → ℕ → ℝ → ℝ
  | [], c, z => if c = 2 then 0 else pr p r z
  | x :: xs, c, z => (1 - p) * F5 p r xs c (z - p * x) + p * F5 p r xs (c + 1) (z + (1 - p) * x)

lemma ev5_le {L : ℕ → ℕ → ℕ} {p₁ p₂ q₁ q₂ : ℕ} {p S : ℝ} (hb : Bias4 p₁ p₂ q₁ q₂ p S) {r : List ℝ} (hL : LOk L p S r) {U : List WI} {us : List ℝ} (hU : Bd S U us) :
    ∀ {J : List WI} {js : List ℝ}, (∀ w ∈ J, w.s = true) → Bd S J js → ∀ (c P M P' M' : ℕ) (α β : ℝ), (P : ℝ) - M ≤ α * S - p₁ * β → (P' : ℝ) - M' ≤ α * S - p₂ * β →
      (ev5 L p₁ p₂ q₁ q₂ U J c P M P' M' : ℝ) / 65536 ≤ F5 p (sgs U us ++ r) (sgs J js) c ((α - p * β) / S) := by
  have S0 := hb.b.S0
  have e1 := hb.q1
  have e2 := hb.q2
  intro J
  induction J with
  | nil =>
    intro js _ hj c P M P' M' α β h h'
    have e : sgs [] js = [] := by cases js <;> rfl
    rw [e]
    change ((bif Nat.beq c 2 then 0 else ev L p₁ p₂ q₁ q₂ U P M P' M' : ℕ) : ℝ) / 65536 ≤ if c = 2 then 0 else _
    rw [bif_beq]
    split_ifs
    · simp
    · exact ev_le hb hL hU _ _ _ _ _ _ h h'
  | cons w J ih =>
    intro js hs hj c P M P' M' α β h h'
    cases js with
    | nil => exact hj.elim
    | cons a as =>
      obtain ⟨a0, c1, c2, c3⟩ := hj
      have I := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw)) c3
      have f0 : (0 : ℝ) ≤ p₁ := Nat.cast_nonneg _
      have f0' : (0 : ℝ) ≤ p₂ := Nat.cast_nonneg _
      have g0 : (0 : ℝ) ≤ S - p₁ := by rw [← e1]; exact Nat.cast_nonneg _
      have g0' : (0 : ℝ) ≤ S - p₂ := by rw [← e2]; exact Nat.cast_nonneg _
      have l2 := mul_le_mul_of_nonneg_left c1 g0
      have l2' := mul_le_mul_of_nonneg_left c1 g0'
      have u1 := mul_le_mul_of_nonneg_left c2 f0
      have u1' := mul_le_mul_of_nonneg_left c2 f0'
      have z0 : ∀ x : ℝ, (α - p * β) / S - p * x = (α - p * (β + x * S)) / S := fun x => by field_simp; ring
      have z1 : ∀ x : ℝ, (α - p * β) / S + (1 - p) * x = (α + x * S - p * (β + x * S)) / S := fun x => by field_simp; ring
      rw [show sgs (w :: J) (a :: as) = a :: sgs J as by simp [sgs, sg, hs w List.mem_cons_self], F5, z0, z1]
      change ((mixi p₁ p₂ q₁ q₂ (frc (M + p₁ * w.hi) fun M => frc (M' + p₂ * w.hi) fun M' => ev5 L p₁ p₂ q₁ q₂ U J c P M P' M')
        (frc (P + q₁ * w.lo) fun P => frc (P' + q₂ * w.lo) fun P' => ev5 L p₁ p₂ q₁ q₂ U J (c + 1) P M P' M') : ℕ) : ℝ) / 65536 ≤ _
      rw [frc_eq, frc_eq, frc_eq, frc_eq]
      refine mixi_le hb (I _ _ _ _ _ _ _ ?_ ?_) (I _ _ _ _ _ _ _ ?_ ?_) <;> rw [Nat.cast_add, Nat.cast_mul] <;> try rw [e1]
      on_goal 4 => rw [e2]
      all_goals linarith

/-- **The rule of five.** -/
lemma five_pr {p W a b c d e : ℝ} {r : List ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 2 / 5) (hW : W ≤ pr p r 0) (a0 : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e) :
    F5 p r [a, b, c, d, e] 0 0 + 3 * (p ^ 2 * (1 - p) ^ 3) * W ≤ pr p ([a, b, c, d, e] ++ r) 0 := by
  have k := five_pairs h0 h1 hW a0 ab bc cd de (f := fun x => pr p r (x - p * (a + b + c + d + e))) fun _ => rfl
  have q0 : 0 ≤ p ^ 2 * (1 - p) ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _)
  have k := mul_le_mul_of_nonneg_left k q0
  refine le_trans (add_le_add_right (le_trans (le_of_eq (by ring)) k) _) (le_of_eq ?_)
  simp only [List.cons_append, List.nil_append, pr_cons, F5]
  norm_num
  ring_nf

/-! ### Choosing the largest weights of one sign -/

lemma takeS_ok {S : ℝ} (s : Bool) {ws : List WI} : ∀ {as : List ℝ} {b : ℝ} (d : ℕ), 0 ≤ b → Ch S ws as b → ∃ js us, Ch S (takeS s ws d).1 js b ∧
    Bd S (takeS s ws d).2 us ∧ (sgs ws as).Perm (sgs (takeS s ws d).1 js ++ sgs (takeS s ws d).2 us) ∧ (∀ w ∈ (takeS s ws d).1, w.s = s) := by
  induction ws with
  | nil =>
    intro as b d _ h
    cases as with
    | nil => exact ⟨[], [], h, trivial, List.Perm.refl _, by simp [takeS]⟩
    | cons => exact h.elim
  | cons w ws ih =>
    intro as b d b0 h
    cases as with
    | nil => exact h.elim
    | cons a as =>
      obtain ⟨c1, c2, c3, c4⟩ := h
      have a0 := b0.trans c1
      have skip : ∀ d', takeS s (w :: ws) d = ((takeS s ws d').1, w :: (takeS s ws d').2) → ∃ js us, Ch S (takeS s (w :: ws) d).1 js b ∧
          Bd S (takeS s (w :: ws) d).2 us ∧ (sgs (w :: ws) (a :: as)).Perm (sgs (takeS s (w :: ws) d).1 js ++ sgs (takeS s (w :: ws) d).2 us) ∧
          (∀ w' ∈ (takeS s (w :: ws) d).1, w'.s = s) := fun d' e => by
        obtain ⟨js, us, h1, h2, h3, h4⟩ := ih d' a0 c4
        rw [e]
        exact ⟨js, a :: us, h1.mono c1, ⟨a0, c2, c3, h2⟩, (h3.cons _).trans List.perm_middle.symm, h4⟩
      by_cases hs : w.s = s
      · cases d with
        | zero =>
          obtain ⟨js, us, h1, h2, h3, h4⟩ := ih 0 a0 c4
          have e : takeS s (w :: ws) 0 = (w :: (takeS s ws 0).1, (takeS s ws 0).2) := by simp [takeS, hs]
          rw [e]
          exact ⟨a :: js, us, ⟨c1, c2, c3, h1⟩, h2, h3.cons _, by simpa [hs] using h4⟩
        | succ d => exact skip d (by simp [takeS, hs])
      · exact skip d (by simp [takeS, hs])

end

end AK
