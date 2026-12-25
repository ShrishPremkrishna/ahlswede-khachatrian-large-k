import AK.Stable

/-!
# The kinds: the condition `Q`, the examples, the sizes

`Q` is where the maximality of `n_s` in the conjecture enters. A list with two values attains every admitted family (`occurs`).
-/

namespace AK

open Finset KSums

/-! ### The condition of the stability theorem -/

/-- Kinds with "at least" `r` points: all other points of `J`, or none, are a losing pattern. -/
lemma Q_up {τ : Kind} {n k : ℕ} (hn : τ.j + k ≤ n) (h0 : 0 ∉ τ.R) (h : ∀ d ∈ τ.R, d ≤ τ.j → τ.j - d ∉ τ.R) : τ.Q n k := by
  intro d hd hj
  have hR : (τ.j + k : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨τ.j - d, h d hd hj, le_rfl, Or.inl rfl⟩, 0, h0, Nat.zero_le _, ?_⟩
  have : (0 : ℝ) ≤ n - τ.j - k + d := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  rw [Nat.cast_zero, sub_zero]; positivity

/-- The families of the conjecture: at most `s - 1` of `j` points, where `j k < n s ≤ (j + 1) k`. -/
lemma Q_down {s j n k : ℕ} (hn : 2 * k ≤ n) (hk : j + k < n) (hsk : s ≤ k) (h : n * s ≤ (j + 1) * k) :
    (⟨j, range s⟩ : Kind).Q n k := by
  intro d hd _
  rw [mem_range] at hd
  have hj : 2 * s ≤ j + 1 := by
    by_contra hc
    have : (j + 1) * k < 2 * s * k := Nat.mul_lt_mul_of_pos_right (not_le.1 hc) (by omega)
    nlinarith
  have hl : s ≤ j - d := by omega
  refine ⟨⟨j - d, by simp; omega, le_rfl, Or.inl rfl⟩, s, by simp, hl, ?_⟩
  have hkR : (j + k + 1 : ℝ) ≤ n := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have m0 : (0 : ℝ) < n - j - k + d := by linarith
  change (s : ℝ) ≤ (k - s) / (n - j - k + d) * (j - d : ℕ)
  have hdj : d ≤ j := by omega
  rw [div_mul_eq_mul_div, le_div_iff₀ m0, Nat.cast_sub hdj]
  have h' : (n * s : ℝ) ≤ (j + 1) * k := by exact_mod_cast h
  have ds : (d + 1 : ℝ) ≤ s := by exact_mod_cast hd
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma Q_T {n k : ℕ} (h : k + 3 ≤ n) : kT.Q n k := Q_up (by change 3 + k ≤ n; omega) (by decide) (by decide)
lemma Q_P {n k : ℕ} (h : k + 5 ≤ n) : kP.Q n k := Q_up (by change 5 + k ≤ n; omega) (by decide) (by decide)
lemma Q_S {n k : ℕ} (h : k + 1 ≤ n) : kS.Q n k := Q_up (by change 1 + k ≤ n; omega) (by decide) (by decide)
lemma Q_Z {n k : ℕ} (h1 : 1 ≤ k) (h : k + 2 < n) (h2 : 2 * k ≤ n) (h3 : n ≤ 3 * k) : kZ.Q n k :=
  Q_down (s := 1) h2 (by omega) h1 (by omega)
lemma Q_M {n k : ℕ} (h1 : 2 ≤ k) (h : k + 5 < n) (h2 : 2 * k ≤ n) (h3 : n ≤ 3 * k) : kM.Q n k :=
  Q_down (s := 2) h2 (by omega) h1 (by omega)
lemma Q_A {n k : ℕ} (h1 : 1 ≤ k) (h : k + 3 < n) (h2 : 2 * k ≤ n) (h3 : n ≤ 4 * k) : kA.Q n k :=
  Q_down (s := 1) h2 (by omega) h1 (by omega)

/-! ### Examples -/

/-- The list with two values, positive on `J`. -/
lemma sum_two {n : ℕ} (J S : Finset (Fin n)) : ∑ i ∈ S, (if i ∈ J then (n : ℝ) - #J else -#J) = #(S ∩ J) * n - #S * #J := by
  have : ∀ i ∈ S, (if i ∈ J then (n : ℝ) - #J else -#J) = (if i ∈ J then (n : ℝ) else 0) - #J := fun i _ => by split_ifs <;> ring
  rw [sum_congr rfl this, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]

lemma total_two {n : ℕ} (J : Finset (Fin n)) : ∑ i, (if i ∈ J then (n : ℝ) - #J else -#J) = 0 := by
  rw [sum_two, univ_inter, card_univ, Fintype.card_fin]; ring

lemma occurs_up {n k : ℕ} {τ : Kind} {J : Finset (Fin n)} (hJ : #J = τ.j) (h : ∀ r ≤ τ.j, r ∈ τ.R ↔ k * τ.j ≤ r * n) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = fam k τ.R J := by
  refine ⟨_, total_two J, filter_congr fun S hS => ?_⟩
  rw [sum_two, (mem_powersetCard.1 hS).2, hJ, h _ (hJ ▸ card_le_card inter_subset_right), sub_nonneg]
  norm_cast

lemma occurs_down {n k : ℕ} {τ : Kind} {J : Finset (Fin n)} (hJ : #J = τ.j) (h : ∀ r ≤ τ.j, r ∈ τ.R ↔ r * n ≤ k * τ.j) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = fam k τ.R J := by
  refine ⟨fun i => -(if i ∈ J then (n : ℝ) - #J else -#J), by rw [sum_neg_distrib, total_two, neg_zero], filter_congr fun S hS => ?_⟩
  rw [sum_neg_distrib, sum_two, (mem_powersetCard.1 hS).2, hJ, h _ (hJ ▸ card_le_card inter_subset_right), neg_nonneg, sub_nonpos]
  norm_cast

/-- Every admitted family is attained, by a list of total 0. -/
theorem occurs {n k : ℕ} (hk : 1 ≤ k) (h2 : 2 * k < n) {τ : Kind} (hτ : τ ∈ admitted n k) {J : Finset (Fin n)} (hJ : #J = τ.j) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = fam k τ.R J := by
  have T : n < 3 * k → τ = kT → ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = fam k τ.R J := fun h e => by
    subst e; refine occurs_up hJ fun r hr => ?_
    change r ≤ 3 at hr; change r ∈ ({2, 3} : Finset ℕ) ↔ k * 3 ≤ r * n
    interval_cases r <;> simp <;> omega
  have Z : τ = kZ → ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = fam k τ.R J := fun e => by
    subst e; refine occurs_down hJ fun r hr => ?_
    change r ≤ 2 at hr; change r ∈ ({0} : Finset ℕ) ↔ r * n ≤ k * 2
    interval_cases r <;> simp <;> omega
  have S : τ = kS → ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = fam k τ.R J := fun e => by
    subst e; refine occurs_up hJ fun r hr => ?_
    change r ≤ 1 at hr; change r ∈ ({1} : Finset ℕ) ↔ k * 1 ≤ r * n
    interval_cases r <;> simp <;> omega
  unfold admitted at hτ
  split_ifs at hτ with c1 c2 c3 c4 <;> simp only [mem_insert, mem_singleton] at hτ
  · rcases hτ with e | e
    · exact S e
    · subst e; refine occurs_down hJ fun r hr => ?_
      change r ≤ 3 at hr; change r ∈ ({0} : Finset ℕ) ↔ r * n ≤ k * 3
      interval_cases r <;> simp <;> omega
  · exact S hτ
  · rcases hτ with e | e | e
    · exact T (by omega) e
    · subst e; refine occurs_down hJ fun r hr => ?_
      change r ≤ 5 at hr; change r ∈ ({0, 1} : Finset ℕ) ↔ r * n ≤ k * 5
      interval_cases r <;> simp <;> omega
    · exact Z e
  · rcases hτ with e | e
    · exact T (by omega) e
    · exact Z e
  · rcases hτ with e | e | e
    · exact T (by omega) e
    · subst e; refine occurs_up hJ fun r hr => ?_
      change r ≤ 5 at hr; change r ∈ ({3, 4, 5} : Finset ℕ) ↔ k * 5 ≤ r * n
      interval_cases r <;> simp <;> omega
    · exact Z e

/-! ### Sizes -/

lemma card_fam {n k : ℕ} (R : Finset ℕ) {J : Finset (Fin n)} {j : ℕ} (hJ : #J = j) (hk : j ≤ k) (hR : ∀ r ∈ R, r ≤ j) :
    #(fam k R J) = ∑ r ∈ R, j.choose r * (n - j).choose (k - r) := by
  have h := sum_patterns J Jᶜ disjoint_compl_right (by omega : #J ≤ k) (fun S => if #(S ∩ J) ∈ R then (1 : ℝ) else 0)
  rw [union_compl, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  have e : ∀ D ∈ J.powerset, ∑ S ∈ powersetCard (k - #D) Jᶜ, (if #((D ∪ S) ∩ J) ∈ R then (1 : ℝ) else 0) =
      if #D ∈ R then ((n - j).choose (k - #D) : ℝ) else 0 := fun D hD => by
    have : ∀ S ∈ powersetCard (k - #D) Jᶜ, (if #((D ∪ S) ∩ J) ∈ R then (1 : ℝ) else 0) = if #D ∈ R then 1 else 0 := fun S hS => by
      rw [union_inter_distrib_right, inter_eq_left.2 (mem_powerset.1 hD), disjoint_iff_inter_eq_empty.1
        (disjoint_left.2 fun x hx => mem_compl.1 ((mem_powersetCard.1 hS).1 hx)), union_empty]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_compl, Fintype.card_fin, hJ, nsmul_eq_mul]; split_ifs <;> simp
  rw [sum_congr rfl e, sum_powerset_apply_card (fun d => if d ∈ R then ((n - j).choose (k - d) : ℝ) else 0), hJ] at h
  simp only [nsmul_eq_mul, mul_ite, mul_zero] at h
  rw [← sum_filter] at h
  have : (range (j + 1)).filter (· ∈ R) = R := by
    ext r; simp only [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (hR r h), h⟩⟩
  rw [this] at h
  exact_mod_cast h

variable {n k : ℕ} {J : Finset (Fin n)}

lemma card_T (hk : 3 ≤ k) (hJ : #J = kT.j) : #(fam k kT.R J) = cT n k := by
  rw [card_fam _ (hJ : #J = 3) hk (by decide)]; simp [kT, cT, Nat.choose]
lemma card_M (hk : 5 ≤ k) (hJ : #J = kM.j) : #(fam k kM.R J) = cM n k := by
  rw [card_fam _ (hJ : #J = 5) hk (by decide)]; simp [kM, cM, Nat.choose]
lemma card_P (hk : 5 ≤ k) (hJ : #J = kP.j) : #(fam k kP.R J) = cP n k := by
  rw [card_fam _ (hJ : #J = 5) hk (by decide)]; simp [kP, cP, Nat.choose]; ring
lemma card_Z (hk : 2 ≤ k) (hJ : #J = kZ.j) : #(fam k kZ.R J) = cZ n k := by
  rw [card_fam _ (hJ : #J = 2) hk (by decide)]; simp [kZ, cZ]
lemma card_S (hk : 1 ≤ k) (hJ : #J = kS.j) : #(fam k kS.R J) = cS n k := by
  rw [card_fam _ (hJ : #J = 1) hk (by decide)]; simp [kS, cS]
lemma card_A (hk : 3 ≤ k) (hJ : #J = kA.j) : #(fam k kA.R J) = cA n k := by
  rw [card_fam _ (hJ : #J = 3) hk (by decide)]; simp [kA, cA]

end AK
