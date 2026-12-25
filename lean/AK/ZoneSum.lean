import AK.Five
import AK.ZoneNum

/-!
# Tools for the zone leaf

The sums over patterns, the bounds for the offsets of a pattern, and the kinds by number.
-/

namespace AK

open Finset Real KSums

/-! ### Sums over patterns -/

lemma sumP_eq {ι : Type*} [DecidableEq ι] (f : ℕ → ℕ → ℕ → ℕ) (x y : ι → ℕ) : ∀ (I : List ι), I.Nodup → ∀ a b c : ℕ,
    sumP f (I.map fun i => (x i, y i)) a b c = ∑ A ∈ I.toFinset.powerset, f (a + ∑ i ∈ A, x i) (b + ∑ i ∈ I.toFinset \ A, y i) (c + #A) := by
  intro I
  induction I with
  | nil => intro _ a b c; simp [sumP]
  | cons i I ih =>
    intro h a b c
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have hi : i ∉ I.toFinset := by simpa using h1
    rw [List.map_cons, sumP, ih h2, ih h2, List.toFinset_cons, sum_powerset_insert hi]
    congr 1
    · refine sum_congr rfl fun A hA => ?_
      have iA : i ∉ A := fun h => hi (mem_powerset.1 hA h)
      rw [insert_sdiff_of_notMem _ iA, sum_insert (by simp [hi]), add_assoc]
    · refine sum_congr rfl fun A hA => ?_
      have iA : i ∉ A := fun h => hi (mem_powerset.1 hA h)
      rw [sum_insert iA, card_insert_of_notMem iA, insert_sdiff_insert, sdiff_insert_of_notMem hi, add_assoc]
      congr 1
      ring

lemma sumP_ofFn (f : ℕ → ℕ → ℕ → ℕ) {j : ℕ} (x y : Fin j → ℕ) :
    sumP f (List.ofFn fun i => (x i, y i)) 0 0 0 = ∑ A : Finset (Fin j), f (∑ i ∈ A, x i) (∑ i ∈ Aᶜ, y i) #A := by
  rw [List.ofFn_eq_map, sumP_eq f x y _ (List.nodup_finRange j), List.toFinset_finRange, powerset_univ]
  simp only [zero_add, compl_eq_univ_sdiff]

lemma ex_ofFn {α : Type*} {l : List α} {j : ℕ} (h : l.length = j) : ∃ f : Fin j → α, l = List.ofFn f := by
  subst h; exact ⟨l.get, (List.ofFn_get l).symm⟩

lemma Bd.len {S : ℝ} : ∀ {ws : List WI} {as : List ℝ}, Bd S ws as → as.length = ws.length := by
  intro ws
  induction ws with
  | nil => intro as h; cases as with
    | nil => rfl
    | cons => exact h.elim
  | cons w ws ih => intro as h; cases as with
    | nil => exact h.elim
    | cons a as => simp [ih h.2.2.2]

lemma Bd.ofFn {S : ℝ} : ∀ {j : ℕ} {w : Fin j → WI} {a : Fin j → ℝ}, Bd S (List.ofFn w) (List.ofFn a) →
    (∀ i, 0 ≤ a i ∧ ((w i).lo : ℝ) ≤ a i * S ∧ a i * S ≤ (w i).hi) ∧ sgs (List.ofFn w) (List.ofFn a) = List.ofFn fun i => sg (w i) (a i) := by
  intro j
  induction j with
  | zero => intro w a _; exact ⟨fun i => i.elim0, by simp [sgs]⟩
  | succ j ih =>
    intro w a h
    rw [List.ofFn_succ, List.ofFn_succ] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨k1, k2⟩ := ih h4
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ⟨h1, h2, h3⟩ k1 i
    · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, sgs, k2]

/-! ### Offsets -/

lemma off_split {p : ℝ} {j : ℕ} (a : Fin j → ℝ) (A : Finset (Fin j)) : off p a A = ∑ i ∈ A, a i - p * (∑ i ∈ A, a i + ∑ i ∈ Aᶜ, a i) := by
  rw [off, sum_add_sum_compl]

lemma th_pos {S p x y a b θ p₂ : ℝ} (S0 : 0 < S) (hp : p * S ≤ p₂) (hθ : θ + p₂ ≤ S) (θ0 : 0 ≤ θ + p₂) (ha : a ≤ x * S) (hb : y * S ≤ b) (h0 : 0 ≤ x + y) (h : (θ + p₂) * (a + b) ≤ a * S) :
    θ / S * (x + y) ≤ x - p * (x + y) := by
  have k1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hθ)
  have k2 := mul_le_mul_of_nonneg_left hb θ0
  have k3 := mul_le_mul_of_nonneg_right hp h0
  rw [div_mul_eq_mul_div, div_le_iff₀ S0]
  refine le_of_mul_le_mul_right ?_ S0
  nlinarith

lemma th_neg {S p x y a b θ p₁ : ℝ} (S0 : 0 < S) (hp : p₁ ≤ p * S) (hθ : θ ≤ p₁) (hs : p₁ ≤ S + θ) (ha : x * S ≤ a) (hb : b ≤ y * S) (h0 : 0 ≤ x + y) (h : a * S + θ * (a + b) ≤ p₁ * (a + b)) :
    θ / S * (x + y) ≤ -x - p * (-x + -y) := by
  have k1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hs)
  have k2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hθ)
  have k3 := mul_le_mul_of_nonneg_right hp h0
  rw [div_mul_eq_mul_div, div_le_iff₀ S0]
  refine le_of_mul_le_mul_right ?_ S0
  nlinarith

lemma la_pos {S p x y a b lam p₂ : ℝ} (S0 : 0 < S) (hp : p * S ≤ p₂) (hl : p₂ ≤ S + lam) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (ha : a ≤ x * S) (hb : y * S ≤ b)
    (h : p₂ * (a + b) ≤ a * S + lam * (a + b)) : -(lam / S * (x + y)) ≤ x - p * (x + y) := by
  have k3 := mul_le_mul_of_nonneg_right hp (add_nonneg x0 y0)
  suffices H : p₂ * (x + y) ≤ x * S + lam * (x + y) by
    rw [div_mul_eq_mul_div, neg_le, le_div_iff₀ S0]; nlinarith
  rcases le_total p₂ lam with c | c
  · nlinarith [mul_le_mul_of_nonneg_right c (add_nonneg x0 y0), mul_nonneg x0 S0.le]
  · have k1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hl)
    have k2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 c)
    refine le_of_mul_le_mul_right ?_ S0
    nlinarith

lemma la_neg {S p x y a b lam p₁ : ℝ} (S0 : 0 < S) (hp : p₁ ≤ p * S) (l0 : 0 ≤ p₁ + lam) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (ha : x * S ≤ a) (hb : b ≤ y * S)
    (h : a * S ≤ (p₁ + lam) * (a + b)) : -(lam / S * (x + y)) ≤ -x - p * (-x + -y) := by
  have k3 := mul_le_mul_of_nonneg_right hp (add_nonneg x0 y0)
  suffices H : x * S ≤ (p₁ + lam) * (x + y) by
    rw [div_mul_eq_mul_div, neg_le, le_div_iff₀ S0]; nlinarith
  rcases le_total S (p₁ + lam) with c | c
  · nlinarith [mul_le_mul_of_nonneg_right c x0, mul_nonneg l0 y0]
  · have k1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 c)
    have k2 := mul_le_mul_of_nonneg_left hb l0
    refine le_of_mul_le_mul_right ?_ S0
    nlinarith

/-! ### The leaf -/

/-- The kind of number `i`. -/
def kd (i : ℕ) : Kind := match i with | 0 => kT | 1 => kM | 2 => kP | _ => kZ

lemma kd_j (i : ℕ) : (kd i).j = kdJ i := by
  rcases i with _ | _ | _ | i <;> rfl

lemma kd_R (i : ℕ) {c : ℕ} (hc : c ≤ kdJ i) : kdW i c = true ↔ c ∈ (kd i).R := by
  rcases i with _ | _ | _ | i
  · have : c ≤ 3 := hc
    interval_cases c <;> decide
  · have : c ≤ 5 := hc
    interval_cases c <;> decide
  · have : c ≤ 5 := hc
    interval_cases c <;> decide
  · have : c ≤ 2 := hc
    interval_cases c <;> simp [kdW, kd, kZ]

lemma kd_mem {p : ℝ} {m i : ℕ} (h : kdOK m i = true) (h0 : m = 0 → p < 2 / 5) (h2 : m = 2 → 2 / 5 < p) : kd i ∈ admittedAt p := by
  unfold admittedAt
  rcases i with _ | _ | _ | _ | i
  · split_ifs <;> simp [kd]
  · have := h0 (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_left this]; simp [kd]
  · have := h2 (Nat.eq_of_beq_eq_true h)
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp [kd]
  · split_ifs <;> simp [kd]
  · exact absurd h Bool.false_ne_true

end AK
