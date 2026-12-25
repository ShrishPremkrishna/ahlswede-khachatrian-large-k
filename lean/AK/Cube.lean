import KSums.Layers

/-!
# Two correlated families of independent trials

`me t Ω f` is the mean of `f B` for a random subset `B` of `Ω` that contains each point with probability `t`; `no t r Ω` is the operator that keeps
a point's trial with weight `r` and draws a new one with weight `1 - r`. For `r = -t/(1-t)` the pair of sets is disjoint. A set of
small measure is moved off itself: `(me (no f)^2) ^ L ≤ (me f) ^ (L + 1)` for `0 ≤ f ≤ 1`, where `L` depends on `t` only.
The proof: fourth moments for small `r`, by induction on the points; then the powers of the operator.
-/

set_option linter.unusedSectionVars false

namespace AK

open Finset KSums

section
variable {ι : Type*} [DecidableEq ι]

/-- The mean over a random subset of `Ω`. -/
noncomputable def me (t : ℝ) (Ω : Finset ι) (f : Finset ι → ℝ) : ℝ := ∑ B ∈ Ω.powerset, t ^ #B * (1 - t) ^ (#Ω - #B) * f B

/-- The probability that the second trial of one point is `c` if the first is `b`. -/
noncomputable def ker (t r : ℝ) (b c : Prop) [Decidable b] [Decidable c] : ℝ :=
  (if (b ↔ c) then r else 0) + (1 - r) * if c then t else 1 - t

/-- The operator. -/
noncomputable def no (t r : ℝ) (Ω : Finset ι) (f : Finset ι → ℝ) (B : Finset ι) : ℝ :=
  ∑ C ∈ Ω.powerset, (∏ i ∈ Ω, ker t r (i ∈ B) (i ∈ C)) * f C

variable {t r : ℝ} {Ω : Finset ι} {f g : Finset ι → ℝ}

lemma me_insert {i : ι} (hi : i ∉ Ω) (f : Finset ι → ℝ) :
    me t (insert i Ω) f = (1 - t) * me t Ω f + t * me t Ω (fun B => f (insert i B)) := by
  unfold me
  rw [sum_powerset_insert hi, card_insert_of_notMem hi, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun B hB => ?_) (sum_congr rfl fun B hB => ?_)
  · rw [Nat.succ_sub (card_le_card (mem_powerset.1 hB)), pow_succ]; ring
  · rw [card_insert_of_notMem fun h => hi (mem_powerset.1 hB h), Nat.add_sub_add_right, pow_succ]; ring

lemma me_congr (h : ∀ B ⊆ Ω, f B = g B) : me t Ω f = me t Ω g :=
  sum_congr rfl fun B hB => by rw [h B (mem_powerset.1 hB)]

lemma me_mono (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : ∀ B ⊆ Ω, f B ≤ g B) : me t Ω f ≤ me t Ω g :=
  sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (h B (mem_powerset.1 hB))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _))

lemma me_nonneg (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : ∀ B ⊆ Ω, 0 ≤ f B) : 0 ≤ me t Ω f :=
  sum_nonneg fun B hB => mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)) (h B (mem_powerset.1 hB))

lemma me_add (f g : Finset ι → ℝ) : me t Ω (fun B => f B + g B) = me t Ω f + me t Ω g := by
  simp only [me, mul_add, sum_add_distrib]

lemma me_mul (c : ℝ) (f : Finset ι → ℝ) : me t Ω (fun B => c * f B) = c * me t Ω f := by
  simp only [me, mul_sum]; exact sum_congr rfl fun B _ => by ring

lemma me_const (c : ℝ) : me t Ω (fun _ => c) = c := by
  have := sum_pow_mul_eq_add_pow t (1 - t) Ω
  rw [me, ← sum_mul, this]; simp

/-- Cauchy and Schwarz. -/
lemma me_cs (h0 : 0 ≤ t) (h1 : t ≤ 1) (f g : Finset ι → ℝ) :
    me t Ω (fun B => f B * g B) ^ 2 ≤ me t Ω (fun B => f B ^ 2) * me t Ω (fun B => g B ^ 2) := by
  have w : ∀ B : Finset ι, 0 ≤ t ^ #B * (1 - t) ^ (#Ω - #B) := fun B => mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)
  have := sum_mul_sq_le_sq_mul_sq Ω.powerset (fun B => √(t ^ #B * (1 - t) ^ (#Ω - #B)) * f B) (fun B => √(t ^ #B * (1 - t) ^ (#Ω - #B)) * g B)
  simp only [mul_pow, Real.sq_sqrt (w _)] at this
  refine le_trans (le_of_eq ?_) this
  unfold me; congr 1
  exact sum_congr rfl fun B _ => by nth_rw 1 [← Real.mul_self_sqrt (w B)]; ring

lemma no_add (f g : Finset ι → ℝ) (B : Finset ι) : no t r Ω (fun C => f C + g C) B = no t r Ω f B + no t r Ω g B := by
  simp only [no, mul_add, sum_add_distrib]

lemma no_mul (c : ℝ) (f : Finset ι → ℝ) (B : Finset ι) : no t r Ω (fun C => c * f C) B = c * no t r Ω f B := by
  simp only [no, mul_sum]; exact sum_congr rfl fun B _ => by ring

lemma ker_congr (b c b' c' : Prop) [Decidable b] [Decidable c] [Decidable b'] [Decidable c'] (h : b ↔ b') (h' : c ↔ c') :
    ker t r b c = ker t r b' c' := by
  unfold ker; simp only [h, h']

/-- The operator, one point at a time: the point outside the set. -/
lemma no_out {i : ι} (hi : i ∉ Ω) (f : Finset ι → ℝ) {B : Finset ι} (hB : B ⊆ Ω) :
    no t r (insert i Ω) f B = no t r Ω (fun C => (r + (1 - r) * (1 - t)) * f C + (1 - r) * t * f (insert i C)) B := by
  have hB' : i ∉ B := fun h => hi (hB h)
  rw [no_add, no_mul, no_mul]
  unfold no
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun C hC => ?_) (sum_congr rfl fun C hC => ?_)
  · have : i ∉ C := fun h => hi (mem_powerset.1 hC h)
    rw [prod_insert hi, show ker t r (i ∈ B) (i ∈ C) = r + (1 - r) * (1 - t) by simp [ker, hB', this]]; ring
  · have hC' : i ∉ C := fun h => hi (mem_powerset.1 hC h)
    rw [prod_insert hi, show ker t r (i ∈ B) (i ∈ insert i C) = (1 - r) * t by simp [ker, hB'],
      prod_congr rfl fun j hj => ker_congr (j ∈ B) (j ∈ insert i C) (j ∈ B) (j ∈ C) Iff.rfl
        (by simp [show j ≠ i from fun h => hi (h ▸ hj)])]; ring

/-- The point inside the set. -/
lemma no_in {i : ι} (hi : i ∉ Ω) (f : Finset ι → ℝ) {B : Finset ι} (_ : B ⊆ Ω) :
    no t r (insert i Ω) f (insert i B) = no t r Ω (fun C => (1 - r) * (1 - t) * f C + (r + (1 - r) * t) * f (insert i C)) B := by
  rw [no_add, no_mul, no_mul]
  unfold no
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun C hC => ?_) (sum_congr rfl fun C hC => ?_)
  · have : i ∉ C := fun h => hi (mem_powerset.1 hC h)
    rw [prod_insert hi, show ker t r (i ∈ insert i B) (i ∈ C) = (1 - r) * (1 - t) by simp [ker, this],
      prod_congr rfl fun j hj => ker_congr (j ∈ insert i B) (j ∈ C) (j ∈ B) (j ∈ C)
        (by simp [show j ≠ i from fun h => hi (h ▸ hj)]) Iff.rfl]; ring
  · rw [prod_insert hi, show ker t r (i ∈ insert i B) (i ∈ insert i C) = r + (1 - r) * t by simp [ker],
      prod_congr rfl fun j hj => ker_congr (j ∈ insert i B) (j ∈ insert i C) (j ∈ B) (j ∈ C)
        (by simp [show j ≠ i from fun h => hi (h ▸ hj)]) (by simp [show j ≠ i from fun h => hi (h ▸ hj)])]; ring

/-- The operator is symmetric, and its square has `r ^ 2`. -/
lemma me_no_no (Ω : Finset ι) : ∀ f g : Finset ι → ℝ, me t Ω (fun B => no t r Ω f B * no t r Ω g B) = me t Ω (fun B => f B * no t (r ^ 2) Ω g B) := by
  induction Ω using Finset.induction_on with
  | empty => intro f g; simp [me, no]
  | insert i Ω hi ih =>
    intro f g
    rw [me_insert hi, me_insert hi, me_congr fun B hB => by rw [no_out hi f hB, no_out hi g hB],
      me_congr (f := fun B => no t r (insert i Ω) f (insert i B) * _) fun B hB => by rw [no_in hi f hB, no_in hi g hB],
      me_congr (f := fun B => f B * _) fun B hB => by rw [no_out hi g hB],
      me_congr (f := fun B => f (insert i B) * _) fun B hB => by rw [no_in hi g hB], ih, ih]
    simp only [no_add, no_mul]
    have e : ∀ (a b c d : ℝ) (f0 f1 g0 g1 : Finset ι → ℝ), me t Ω (fun B => (a * f0 B + b * f1 B) * (c * g0 B + d * g1 B)) =
        a * c * me t Ω (fun B => f0 B * g0 B) + a * d * me t Ω (fun B => f0 B * g1 B) + b * c * me t Ω (fun B => f1 B * g0 B) +
          b * d * me t Ω (fun B => f1 B * g1 B) := fun a b c d f0 f1 g0 g1 => by
      rw [← me_mul, ← me_mul, ← me_mul, ← me_mul, ← me_add, ← me_add, ← me_add]; exact me_congr fun B _ => by ring
    have e' : ∀ (c d : ℝ) (f0 g0 g1 : Finset ι → ℝ), me t Ω (fun B => f0 B * (c * g0 B + d * g1 B)) =
        c * me t Ω (fun B => f0 B * g0 B) + d * me t Ω (fun B => f0 B * g1 B) := fun c d f0 g0 g1 => by
      rw [← me_mul, ← me_mul, ← me_add]; exact me_congr fun B _ => by ring
    rw [e, e, e', e']; ring

lemma me_symm (Ω : Finset ι) : ∀ f g : Finset ι → ℝ, me t Ω (fun B => no t r Ω f B * g B) = me t Ω (fun B => f B * no t r Ω g B) := by
  induction Ω using Finset.induction_on with
  | empty => intro f g; simp [me, no]
  | insert i Ω hi ih =>
    intro f g
    rw [me_insert hi, me_insert hi, me_congr fun B hB => by rw [no_out hi f hB],
      me_congr (f := fun B => no t r (insert i Ω) f (insert i B) * _) fun B hB => by rw [no_in hi f hB],
      me_congr (f := fun B => f B * _) fun B hB => by rw [no_out hi g hB],
      me_congr (f := fun B => f (insert i B) * _) fun B hB => by rw [no_in hi g hB], ih, ih]
    simp only [no_add, no_mul]
    have e' : ∀ (c d : ℝ) (f0 g0 g1 : Finset ι → ℝ), me t Ω (fun B => f0 B * (c * g0 B + d * g1 B)) =
        c * me t Ω (fun B => f0 B * g0 B) + d * me t Ω (fun B => f0 B * g1 B) := fun c d f0 g0 g1 => by
      rw [← me_mul, ← me_mul, ← me_add]; exact me_congr fun B _ => by ring
    have e : ∀ (c d : ℝ) (f0 f1 g0 : Finset ι → ℝ), me t Ω (fun B => (c * f0 B + d * f1 B) * g0 B) =
        c * me t Ω (fun B => f0 B * g0 B) + d * me t Ω (fun B => f1 B * g0 B) := fun c d f0 f1 g0 => by
      rw [← me_mul, ← me_mul, ← me_add]; exact me_congr fun B _ => by ring
    rw [e, e, e', e']; ring

/-- The operator keeps the mean. -/
lemma me_no (Ω : Finset ι) : ∀ f : Finset ι → ℝ, me t Ω (no t r Ω f) = me t Ω f := by
  induction Ω using Finset.induction_on with
  | empty => intro f; simp [me, no]
  | insert i Ω hi ih =>
    intro f
    rw [me_insert hi, me_insert hi, me_congr fun B hB => no_out hi f hB, me_congr (f := fun B => no t r (insert i Ω) f (insert i B)) fun B hB => no_in hi f hB,
      ih, ih, me_add, me_add, me_mul, me_mul, me_mul, me_mul]; ring

/-- Fourth moments: for small `r` the fourth moment of `no f` is at most the square of the second moment of `f`. -/
lemma four (h0 : 0 < t) (h1 : t < 1) (hr : 2 * r ^ 2 ≤ t * (1 - t)) (Ω : Finset ι) :
    ∀ f : Finset ι → ℝ, me t Ω (fun B => no t r Ω f B ^ 4) ≤ me t Ω (fun B => f B ^ 2) ^ 2 := by
  have q0 : 0 < 1 - t := by linarith
  induction Ω using Finset.induction_on with
  | empty => intro f; simp [me, no]; exact le_of_eq (by ring)
  | insert i Ω hi ih =>
    intro f
    set m : Finset ι → ℝ := fun C => (1 - t) * f C + t * f (insert i C)
    set d : Finset ι → ℝ := fun C => f (insert i C) - f C
    set U := no t r Ω m
    set V := no t r Ω d
    have e0 : ∀ B ⊆ Ω, no t r (insert i Ω) f B = U B - r * t * V B := fun B hB => by
      rw [no_out hi f hB, show U B - r * t * V B = U B + -(r * t) * V B by ring, ← no_mul, ← no_add]; congr 1; funext C; simp only [m, d]; ring
    have e1 : ∀ B ⊆ Ω, no t r (insert i Ω) f (insert i B) = U B + r * (1 - t) * V B := fun B hB => by
      rw [no_in hi f hB, ← no_mul, ← no_add]; congr 1; funext C; simp only [m, d]; ring
    rw [me_insert hi, me_insert hi, me_congr fun B hB => by rw [e0 B hB], me_congr (f := fun B => no t r (insert i Ω) f (insert i B) ^ 4) fun B hB => by rw [e1 B hB]]
    set M := me t Ω (fun B => m B ^ 2)
    set D := me t Ω (fun B => d B ^ 2)
    have M0 : 0 ≤ M := me_nonneg h0.le h1.le fun _ _ => sq_nonneg _
    have D0 : 0 ≤ D := me_nonneg h0.le h1.le fun _ _ => sq_nonneg _
    have R : (1 - t) * me t Ω (fun B => f B ^ 2) + t * me t Ω (fun B => f (insert i B) ^ 2) = M + t * (1 - t) * D := by
      rw [← me_mul, ← me_mul, ← me_mul, ← me_add, ← me_add]; exact me_congr fun B _ => by simp only [m, d]; ring
    rw [R]
    have u4 : me t Ω (fun B => U B ^ 4) ≤ M ^ 2 := ih m
    have v4 : me t Ω (fun B => V B ^ 4) ≤ D ^ 2 := ih d
    set X := me t Ω (fun B => U B ^ 2 * V B ^ 2)
    have x : X ≤ M * D := by
      have h := me_cs (Ω := Ω) h0.le h1.le (fun B => U B ^ 2) (fun B => V B ^ 2)
      simp only [← pow_mul] at h
      have h4 : 0 ≤ me t Ω (fun B => V B ^ 4) := me_nonneg h0.le h1.le fun _ _ => by positivity
      refine abs_le_of_sq_le_sq' (h.trans ((mul_le_mul u4 v4 h4 (sq_nonneg M)).trans (le_of_eq (by ring)))) (mul_nonneg M0 D0) |>.2
    have X0 : 0 ≤ X := me_nonneg h0.le h1.le fun _ _ => by positivity
    have V0 : 0 ≤ me t Ω (fun B => V B ^ 4) := me_nonneg h0.le h1.le fun _ _ => by positivity
    set s := t * (1 - t) with hs
    have s0 : 0 < s := mul_pos h0 q0
    have s1 : s ≤ 1 / 4 := by rw [hs]; nlinarith [sq_nonneg (t - 1 / 2)]
    have step : (1 - t) * me t Ω (fun B => (U B - r * t * V B) ^ 4) + t * me t Ω (fun B => (U B + r * (1 - t) * V B) ^ 4) ≤
        me t Ω (fun B => U B ^ 4) + 8 * r ^ 2 * s * X + 3 * r ^ 4 * s * me t Ω (fun B => V B ^ 4) := by
      rw [← me_mul, ← me_mul, ← me_mul, ← me_mul, ← me_add, ← me_add, ← me_add]
      refine me_mono h0.le h1.le fun B _ => ?_
      have k1 : s * (1 - 2 * t) * (4 * r ^ 3 * (U B * V B ^ 3)) ≤ s * (2 * (r ^ 2 * (U B ^ 2 * V B ^ 2)) + 2 * (r ^ 4 * V B ^ 4)) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ s0.le
        have p1 : 0 ≤ (1 - t) * (r * (U B * V B) - r ^ 2 * V B ^ 2) ^ 2 := mul_nonneg q0.le (sq_nonneg _)
        have p2 : 0 ≤ t * (r * (U B * V B) + r ^ 2 * V B ^ 2) ^ 2 := mul_nonneg h0.le (sq_nonneg _)
        nlinarith
      have k2 : s * (1 - 3 * t * (1 - t)) * (r ^ 4 * V B ^ 4) ≤ s * (r ^ 4 * V B ^ 4) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_pos s0 s0]) (by positivity)
      have k3 : (1 - t) * (U B - r * t * V B) ^ 4 + t * (U B + r * (1 - t) * V B) ^ 4 = U B ^ 4 + 6 * r ^ 2 * s * (U B ^ 2 * V B ^ 2) +
          s * (1 - 2 * t) * (4 * r ^ 3 * (U B * V B ^ 3)) + s * (1 - 3 * t * (1 - t)) * (r ^ 4 * V B ^ 4) := by rw [hs]; ring
      rw [k3]; linarith
    refine step.trans ?_
    have a1 : 8 * r ^ 2 * s * X ≤ 2 * s * (M * D) := by
      have : 8 * r ^ 2 * s ≤ 2 * s := by nlinarith
      exact mul_le_mul this x X0 (by positivity)
    have a2 : 3 * r ^ 4 * s * me t Ω (fun B => V B ^ 4) ≤ s ^ 2 * D ^ 2 := by
      have : 3 * r ^ 4 * s ≤ s ^ 2 := by
        have : 3 * r ^ 4 ≤ s := by nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (sub_nonneg.2 hr)]
        nlinarith
      exact mul_le_mul this v4 V0 (by positivity)
    nlinarith

variable (h0 : 0 < t) (h1 : t < 1)
include h0 h1

/-- For small `r` and `0 ≤ g ≤ 1`. -/
lemma base (hr : 2 * r ^ 2 ≤ t * (1 - t)) (hg : ∀ B, 0 ≤ g B) (hg' : ∀ B, g B ≤ 1) :
    me t Ω (fun B => no t r Ω g B ^ 2) ^ 2 ≤ me t Ω g ^ 3 := by
  set h := no t r Ω g
  set k := no t r Ω h
  set e := me t Ω (fun B => h B ^ 2)
  set v := me t Ω g
  have v0 : 0 ≤ v := me_nonneg h0.le h1.le fun B _ => hg B
  have e0 : 0 ≤ e := me_nonneg h0.le h1.le fun _ _ => sq_nonneg _
  have e1 : e = me t Ω (fun B => g B * k B) := by
    rw [← me_symm]; exact me_congr fun B _ => sq _
  have a1 : e ^ 2 ≤ v * me t Ω (fun B => g B * k B ^ 2) := by
    have := me_cs (Ω := Ω) h0.le h1.le (fun B => √(g B)) (fun B => √(g B) * k B)
    simp only [← mul_assoc, Real.mul_self_sqrt (hg _), mul_pow, Real.sq_sqrt (hg _)] at this
    rwa [← e1] at this
  have a2 : me t Ω (fun B => g B * k B ^ 2) ^ 2 ≤ v * me t Ω (fun B => k B ^ 4) := by
    have := me_cs (Ω := Ω) h0.le h1.le g (fun B => k B ^ 2)
    simp only [← pow_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right (me_mono h0.le h1.le fun B _ => ?_)
      (show 0 ≤ me t Ω (fun B => k B ^ 4) from me_nonneg h0.le h1.le fun _ _ => by positivity))
    nlinarith [hg B, hg' B]
  have a3 : me t Ω (fun B => k B ^ 4) ≤ e ^ 2 := four h0 h1 hr Ω h
  rcases e0.eq_or_lt with z | z
  · rw [← z]; simpa using pow_nonneg v0 3
  have : (e ^ 2) ^ 2 ≤ v ^ 3 * e ^ 2 := by
    calc (e ^ 2) ^ 2 ≤ (v * me t Ω (fun B => g B * k B ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg e) a1 2
      _ = v ^ 2 * me t Ω (fun B => g B * k B ^ 2) ^ 2 := by ring
      _ ≤ v ^ 2 * (v * e ^ 2) := by gcongr; exact a2.trans (by gcongr)
      _ = _ := by ring
  exact le_of_mul_le_mul_right (by linarith) (pow_pos z 2)

/-- Halving the exponent of `r`. -/
lemma halve (hg : ∀ B, 0 ≤ g B) (hg' : ∀ B, g B ≤ 1) :
    me t Ω (fun B => no t r Ω g B ^ 2) ^ 2 ≤ me t Ω g * me t Ω (fun B => no t (r ^ 2) Ω g B ^ 2) := by
  have e : me t Ω (fun B => no t r Ω g B ^ 2) = me t Ω (fun B => g B * no t (r ^ 2) Ω g B) := by
    rw [← me_no_no]; exact me_congr fun B _ => sq _
  rw [e]
  refine (me_cs h0.le h1.le g _).trans (mul_le_mul_of_nonneg_right (me_mono h0.le h1.le fun B _ => ?_) (me_nonneg h0.le h1.le fun _ _ => sq_nonneg _))
  nlinarith [hg B, hg' B]

lemma chain (hg : ∀ B, 0 ≤ g B) (hg' : ∀ B, g B ≤ 1) : ∀ (j : ℕ) (r : ℝ), 2 * (r ^ 2 ^ j) ^ 2 ≤ t * (1 - t) →
    me t Ω (fun B => no t r Ω g B ^ 2) ^ 2 ^ (j + 1) ≤ me t Ω g ^ (2 ^ (j + 1) + 1) := by
  have v0 : 0 ≤ me t Ω g := me_nonneg h0.le h1.le fun B _ => hg B
  intro j
  induction j with
  | zero => intro r hr; simpa using base h0 h1 (Ω := Ω) (by simpa using hr) hg hg'
  | succ j ih =>
    intro r hr
    have := ih (r ^ 2) (by rwa [show (r ^ 2) ^ 2 ^ j = r ^ 2 ^ (j + 1) by rw [← pow_mul, ← pow_succ']])
    calc me t Ω (fun B => no t r Ω g B ^ 2) ^ 2 ^ (j + 1 + 1)
        = (me t Ω (fun B => no t r Ω g B ^ 2) ^ 2) ^ 2 ^ (j + 1) := by rw [← pow_mul, ← pow_succ']
      _ ≤ (me t Ω g * me t Ω (fun B => no t (r ^ 2) Ω g B ^ 2)) ^ 2 ^ (j + 1) := pow_le_pow_left₀ (sq_nonneg _) (halve h0 h1 hg hg') _
      _ = me t Ω g ^ 2 ^ (j + 1) * me t Ω (fun B => no t (r ^ 2) Ω g B ^ 2) ^ 2 ^ (j + 1) := mul_pow _ _ _
      _ ≤ me t Ω g ^ 2 ^ (j + 1) * me t Ω g ^ (2 ^ (j + 1) + 1) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; ring

omit [DecidableEq ι] in
/-- The number of doublings needed. -/
lemma exists_doubling (hr : |r| < 1) : ∃ m : ℕ, 2 * (r ^ 2 ^ m) ^ 2 ≤ t * (1 - t) := by
  have s0 : 0 < t * (1 - t) := mul_pos h0 (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < t * (1 - t) / 2) hr
  refine ⟨m, ?_⟩
  have a1 : |r| ^ 2 ^ m ≤ |r| ^ m := pow_le_pow_of_le_one (abs_nonneg r) hr.le (Nat.lt_two_pow_self).le
  have a2 : 0 ≤ |r| ^ 2 ^ m := by positivity
  have a3 : |r| ^ 2 ^ m ≤ 1 := pow_le_one₀ (abs_nonneg r) hr.le
  rw [← sq_abs, abs_pow]; nlinarith

/-- **Two correlated sets rarely both hit small families.** -/
theorem corr {m : ℕ} (hj : 2 * (r ^ 2 ^ m) ^ 2 ≤ t * (1 - t)) (hf : ∀ B, 0 ≤ f B) (hf' : ∀ B, f B ≤ 1) (hg : ∀ B, 0 ≤ g B)
    (hg' : ∀ B, g B ≤ 1) : me t Ω (fun B => f B * no t r Ω g B) ^ (2 * 2 ^ (m + 1)) ≤ me t Ω f ^ 2 ^ (m + 1) * me t Ω g ^ (2 ^ (m + 1) + 1) := by
  have c := chain h0 h1 (Ω := Ω) hg hg' m r hj
  have u0 : 0 ≤ me t Ω f := me_nonneg h0.le h1.le fun B _ => hf B
  have e0 : 0 ≤ me t Ω (fun B => no t r Ω g B ^ 2) := me_nonneg h0.le h1.le fun _ _ => sq_nonneg _
  have b : me t Ω (fun B => f B * no t r Ω g B) ^ 2 ≤ me t Ω f * me t Ω (fun B => no t r Ω g B ^ 2) :=
    (me_cs h0.le h1.le f _).trans (mul_le_mul_of_nonneg_right (me_mono h0.le h1.le fun B _ => by nlinarith [hf B, hf' B]) e0)
  calc _ = (me t Ω (fun B => f B * no t r Ω g B) ^ 2) ^ 2 ^ (m + 1) := pow_mul _ _ _
    _ ≤ (me t Ω f * me t Ω (fun B => no t r Ω g B ^ 2)) ^ 2 ^ (m + 1) := pow_le_pow_left₀ (sq_nonneg _) b _
    _ = me t Ω f ^ 2 ^ (m + 1) * me t Ω (fun B => no t r Ω g B ^ 2) ^ 2 ^ (m + 1) := mul_pow _ _ _
    _ ≤ _ := by gcongr

end

end AK
