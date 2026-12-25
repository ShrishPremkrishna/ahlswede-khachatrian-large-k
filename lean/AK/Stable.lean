import AK.Small
import AK.Mean
import AK.Statement

/-!
# Stability: a family of nonnegative `k`-sums near one of the families, and not larger, is that family

One argument for all kinds `τ` that satisfy the condition `Kind.Q`. Among the winning patterns `D ⊆ J` take the one that loses most often. If
`D ∪ S` loses, then the points outside `S` have a large sum; for a suitable losing pattern `E` a random set `T` off `S` then wins with `E`
with probability at least a constant (`AK/Mean.lean`). The count bounds the wins by the losses. So the two families of `S` and of `T` have
comparable densities and are hit together too often for `AK/Small.lean`, unless there are no losses.
-/

namespace AK

open Finset KSums

section
variable {ι : Type} [DecidableEq ι]

/-- Some `e` of the numbers have at least the mean sum of `e` of them. -/
lemma exists_top (L : Finset ι) (x : ι → ℝ) {e : ℕ} (he : e ≤ #L) : ∃ E ⊆ L, #E = e ∧ (e : ℝ) / #L * ∑ i ∈ L, x i ≤ ∑ i ∈ E, x i := by
  by_contra hc
  push Not at hc
  have m := mean_lin x he
  have lt : lmean L e (fun S => ∑ i ∈ S, x i) < (e : ℝ) / #L * ∑ i ∈ L, x i := by
    rw [lmean, div_lt_iff₀ (choose_cast_pos he)]
    calc _ < ∑ S ∈ powersetCard e L, (e : ℝ) / #L * ∑ i ∈ L, x i :=
          sum_lt_sum_of_nonempty (powersetCard_nonempty.2 he) fun S hS => hc S (mem_powersetCard.1 hS).1 (mem_powersetCard.1 hS).2
      _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring
  linarith

/-- The losing pattern that is used. -/
lemma exists_E {R : Finset ℕ} (L : Finset ι) (x : ι → ℝ) (θ : ℕ → ℝ) (h1 : ∀ e ≤ #L, θ e ≤ 1)
    (q1 : ∃ e ∉ R, e ≤ #L ∧ (e = #L ∨ θ e * #L ≤ e)) (q2 : ∃ e ∉ R, e ≤ #L ∧ (e : ℝ) ≤ θ e * #L) :
    ∃ E ⊆ L, #E ∉ R ∧ θ #E * ∑ i ∈ L, x i ≤ ∑ i ∈ E, x i := by
  rcases Nat.eq_zero_or_pos (#L) with z | z
  · obtain ⟨e, he, hl, -⟩ := q1
    have : L = ∅ := card_eq_zero.1 z
    obtain rfl : e = 0 := by omega
    exact ⟨∅, empty_subset _, by simpa using he, by simp [this]⟩
  have zR : (0 : ℝ) < #L := by exact_mod_cast z
  rcases le_total 0 (∑ i ∈ L, x i) with s | s
  · obtain ⟨e, he, hl, h | h⟩ := q1
    · subst h
      exact ⟨L, Subset.rfl, he, mul_le_of_le_one_left s (h1 _ le_rfl)⟩
    · obtain ⟨E, hE, rfl, hx⟩ := exists_top L x hl
      exact ⟨E, hE, he, (mul_le_mul_of_nonneg_right ((le_div_iff₀ zR).2 h) s).trans hx⟩
  · obtain ⟨e, he, hl, h⟩ := q2
    obtain ⟨E, hE, rfl, hx⟩ := exists_top L x hl
    exact ⟨E, hE, he, (mul_le_mul_of_nonpos_right ((div_le_iff₀ zR).2 h) s).trans hx⟩

/-- The `k`-sets by their pattern on `J`. -/
lemma sum_patterns (J Ω : Finset ι) (hd : Disjoint J Ω) {k : ℕ} (hk : #J ≤ k) (F : Finset ι → ℝ) :
    ∑ S ∈ powersetCard k (J ∪ Ω), F S = ∑ D ∈ J.powerset, ∑ S ∈ powersetCard (k - #D) Ω, F (D ∪ S) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun S _ => ⟨S ∩ J, S ∩ Ω⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D, S⟩ hx
    simp only [mem_sigma, mem_powerset, mem_powersetCard] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨union_subset_union h1 h2, ?_⟩
    have := card_le_card h1
    rw [card_union_of_disjoint (disjoint_of_subset_left h1 (disjoint_of_subset_right h2 hd)), h3]; omega
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    simp only [mem_sigma, mem_powerset, mem_powersetCard]
    refine ⟨inter_subset_right, inter_subset_right, ?_⟩
    have e : S ∩ J ∪ S ∩ Ω = S := by rw [← inter_union_distrib_left, inter_eq_left.2 h1]
    have : #(S ∩ J) + #(S ∩ Ω) = k := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)), e, h2]
    omega
  · rintro ⟨D, S⟩ hx
    simp only [mem_sigma, mem_powerset, mem_powersetCard] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have a1 : (D ∪ S) ∩ J = D := by
      rw [union_inter_distrib_right, inter_eq_left.2 h1, disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h2 hd.symm), union_empty]
    have a2 : (D ∪ S) ∩ Ω = S := by
      rw [union_inter_distrib_right, inter_eq_left.2 h2, disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left h1 hd), empty_union]
    simp only [a1, a2]
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    exact (inter_union_distrib_left S J Ω).symm.trans (inter_eq_left.2 h1)
  · intro x _; rfl

end

/-- Binomial coefficients a bounded number of steps away. -/
lemma choose_lower {c : ℝ} (hc : 0 ≤ c) {n k : ℕ} : ∀ (j e : ℕ), e ≤ j → c * n ≤ k - j → c * n ≤ n - k - j → c ^ j * n.choose k ≤ (n - j).choose (k - e) := by
  intro j
  induction j with
  | zero => intro e he _ _; obtain rfl : e = 0 := by omega
            simp
  | succ j ih =>
    intro e he h1 h2
    push_cast at h1 h2
    have cn : 0 ≤ c * n := by positivity
    have nk : ((k + j + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have nk := Nat.cast_le.1 nk
    have kj : ((j + 1 : ℕ) : ℝ) ≤ k := by push_cast; linarith
    have kj := Nat.cast_le.1 kj
    obtain ⟨M, hM⟩ : ∃ M, n - j = M + 1 := ⟨n - j - 1, by omega⟩
    have hM' : n - (j + 1) = M := by omega
    have MR : (M : ℝ) + 1 = n - j := by
      have : ((M + 1 : ℕ) : ℝ) = (n - j : ℕ) := by rw [hM]
      rw [Nat.cast_sub (by omega)] at this; push_cast at this; exact this
    have M0 : (0 : ℝ) < M + 1 := by positivity
    have Mn : (M : ℝ) + 1 ≤ n := by rw [MR]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have key : ∀ e' ≤ j, c * n ≤ (if e = 0 then ((M : ℝ) + 1 - k) else k - e') → (e = 0 ∧ e' = 0 ∨ e = e' + 1) →
        c ^ (j + 1) * n.choose k ≤ (n - (j + 1)).choose (k - e) := fun e' he' hb hee => by
      have i := ih e' he' (by linarith) (by linarith)
      rw [hM] at i
      rw [hM']
      refine le_of_mul_le_mul_left ?_ M0
      have step : c * (M + 1) * ((M + 1).choose (k - e') : ℝ) ≤ (M + 1) * M.choose (k - e) := by
        have p : (0 : ℝ) ≤ (M + 1).choose (k - e') := Nat.cast_nonneg _
        have q : c * (M + 1) ≤ c * n := by gcongr
        rcases hee with ⟨rfl, rfl⟩ | rfl
        · have := choose_down M k (by omega)
          push_cast at this
          simp only [Nat.sub_zero, ite_true] at hb p ⊢
          rw [this]; gcongr; linarith
        · have := Nat.add_one_mul_choose_eq M (k - (e' + 1))
          rw [show k - (e' + 1) + 1 = k - e' by omega] at this
          have : ((M : ℝ) + 1) * M.choose (k - (e' + 1)) = (M + 1).choose (k - e') * (k - e' : ℕ) := by exact_mod_cast this
          rw [this, mul_comm (((M + 1).choose (k - e') : ℕ) : ℝ), Nat.cast_sub (by omega)]
          simp only [Nat.succ_ne_zero, ite_false] at hb
          gcongr; linarith
      calc ((M : ℝ) + 1) * (c ^ (j + 1) * n.choose k) = c * (M + 1) * (c ^ j * n.choose k) := by ring
        _ ≤ c * (M + 1) * (M + 1).choose (k - e') := by gcongr
        _ ≤ _ := step
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · exact key 0 (Nat.zero_le _) (by simp only [ite_true]; rw [MR]; linarith) (Or.inl ⟨rfl, rfl⟩)
    · refine key (e - 1) (by omega) ?_ (Or.inr (by omega))
      rw [ite_eq_right (by omega)]
      have : ((e - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : e - 1 ≤ j)
      linarith

end AK
