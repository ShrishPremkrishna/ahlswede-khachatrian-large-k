import AK.Transfer
import AK.Gap

/-!
# Families against probabilities

The comparison of `AK/Transfer.lean`, summed over the patterns on `J`: for one shift of the numbers, all sets `J` of at most five indices
and all sets `R` of sizes (`approx`); and the fraction of the `k`-sets in a family (`fam_dens`).
-/

namespace AK

open Finset hiding dens
open Real KSums

variable {n : ℕ}

lemma ind_pat (A : Prop) [Decidable A] (S J : Finset (Fin n)) (R : Finset ℕ) :
    (if A ∧ #(S ∩ J) ∈ R then (1 : ℝ) else 0) = ∑ e ∈ J.powerset with #e ∈ R, if A ∧ S ∩ J = e then 1 else 0 := by
  by_cases hA : A
  · simp only [hA, true_and]
    rw [sum_ite_eq]
    simp
  · simp [hA]

lemma dens_pat (k : ℕ) (A : Finset (Fin n) → Prop) (J : Finset (Fin n)) (R : Finset ℕ) :
    dens k (fun S => A S ∧ #(S ∩ J) ∈ R) = ∑ e ∈ J.powerset with #e ∈ R, dens k (fun S => A S ∧ S ∩ J = e) := by
  classical
  simp only [dens_eq]
  rw [← lmean_sum]
  exact lmean_congr fun S _ _ => ind_pat _ _ _ _

lemma prodP_pat (p : ℝ) (A : Finset (Fin n) → Prop) (J : Finset (Fin n)) (R : Finset ℕ) :
    prodP p (fun S => A S ∧ #(S ∩ J) ∈ R) = ∑ e ∈ J.powerset with #e ∈ R, prodP p (fun S => A S ∧ S ∩ J = e) := by
  classical
  simp only [prodP_eq]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_sum, ind_pat]

/-- The comparison for all patterns with sizes in `R`, with one shift for all `J` and `R`. -/
theorem approx {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k ≤ n → n ≤ 5 * k → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → ∃ b : ℝ,
    ∀ (J : Finset (Fin n)) (R : Finset ℕ), #J ≤ 5 →
      |dens k (fun S => 0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ R) - prodP (k / n : ℝ) (fun B => Half (k / n) (fun i => x i - b) B ∧ #(B ∩ J) ∈ R)| ≤ ε ∧
      |dens k (fun S => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ R) - prodP (k / n : ℝ) (fun B => ¬Half (k / n) (fun i => x i - b) B ∧ #(B ∩ J) ∈ R)| ≤ ε := by
  obtain ⟨K, H⟩ := transfer5 (ε / 32) (by positivity)
  refine ⟨K, fun k hk n h1 h2 x hx => ?_⟩
  obtain ⟨b, hb⟩ := H k hk n h1 h2 x hx
  refine ⟨b, fun J R hJ => ?_⟩
  have c : (#(J.powerset.filter fun e => #e ∈ R) : ℝ) ≤ 32 := by
    have := card_le_card (filter_subset (fun e => #e ∈ R) J.powerset)
    rw [card_powerset] at this
    exact_mod_cast this.trans (Nat.pow_le_pow_right (by norm_num) hJ)
  have s : ∀ f g : Finset (Fin n) → ℝ, (∀ e ⊆ J, |f e - g e| ≤ ε / 32) →
      |∑ e ∈ J.powerset with #e ∈ R, f e - ∑ e ∈ J.powerset with #e ∈ R, g e| ≤ ε := fun f g h => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ e ∈ J.powerset with #e ∈ R, |f e - g e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ J.powerset with #e ∈ R, ε / 32 := sum_le_sum fun e he => h e (mem_powerset.1 (mem_filter.1 he).1)
      _ = #(J.powerset.filter fun e => #e ∈ R) * (ε / 32) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 32 * (ε / 32) := by gcongr
      _ = ε := by ring
  rw [dens_pat, dens_pat, prodP_pat, prodP_pat]
  exact ⟨s _ _ fun e he => (hb J e hJ he).1, s _ _ fun e he => (hb J e hJ he).2⟩

/-- The probability of a family. -/
lemma prodP_fam (p : ℝ) (τ : Kind) {J : Finset (Fin n)} (hJ : #J = τ.j) : prodP p (fun B => #(B ∩ J) ∈ τ.R) = τ.prob p := by
  classical
  have hm : univ.map (J.orderEmbOfFin hJ).toEmbedding = J := by simp
  rw [prodP_eq]
  unfold wt
  rw [sum_split p (J.orderEmbOfFin hJ).toEmbedding, prob_eq, sum_filter, hm]
  refine sum_congr rfl fun A _ => ?_
  have e : ∀ C ∈ Jᶜ.powerset, p ^ #C * (1 - p) ^ (#Jᶜ - #C) * (if #((A.map (J.orderEmbOfFin hJ).toEmbedding ∪ C) ∩ J) ∈ τ.R then (1 : ℝ) else 0) =
      p ^ #C * (1 - p) ^ (#Jᶜ - #C) * if #A ∈ τ.R then 1 else 0 := fun C hC => by
    have hA : A.map (J.orderEmbOfFin hJ).toEmbedding ⊆ J := by nth_rw 2 [← hm]; exact map_subset_map.2 (subset_univ A)
    rw [union_inter_distrib_right, inter_eq_left.2 hA, disjoint_iff_inter_eq_empty.1
      (disjoint_left.2 fun x hx => mem_compl.1 (mem_powerset.1 hC hx)), union_empty, card_map]
  rw [sum_congr rfl e, ← sum_mul, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  split_ifs <;> simp

lemma dens_add (k : ℕ) (A P : Finset (Fin n) → Prop) : dens k P = dens k (fun S => A S ∧ P S) + dens k (fun S => ¬A S ∧ P S) := by
  classical
  simp only [dens_eq]
  rw [← lmean_add]
  exact lmean_congr fun S _ _ => by by_cases h : A S <;> by_cases h' : P S <;> simp [h, h']

lemma prodP_add (p : ℝ) (A P : Finset (Fin n) → Prop) : prodP p P = prodP p (fun S => A S ∧ P S) + prodP p (fun S => ¬A S ∧ P S) := by
  classical
  simp only [prodP_eq]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun S _ => by by_cases h : A S <;> by_cases h' : P S <;> simp [h, h']

lemma dens_fam (k : ℕ) (R : Finset ℕ) (J : Finset (Fin n)) : dens k (fun S => #(S ∩ J) ∈ R) = #(fam k R J) / (n.choose k : ℝ) := by
  unfold KSums.dens fam; congr!

/-- The fraction of the `k`-sets in a family. -/
theorem fam_dens {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k ≤ n → n ≤ 5 * k → ∀ τ : Kind, τ.j ≤ 5 → ∀ J : Finset (Fin n), #J = τ.j →
    |#(fam k τ.R J) / (n.choose k : ℝ) - τ.prob (k / n)| ≤ ε := by
  obtain ⟨K, H⟩ := approx (ε := ε / 2) (by positivity)
  refine ⟨K, fun k hk n h1 h2 τ hτ J hJ => ?_⟩
  obtain ⟨b, hb⟩ := H k hk n h1 h2 (fun _ => 0) (by simp)
  obtain ⟨a1, a2⟩ := hb J τ.R (hJ ▸ hτ)
  rw [← dens_fam, ← prodP_fam _ τ hJ, dens_add k (fun S => 0 ≤ ∑ i ∈ S, (fun _ => (0 : ℝ)) i),
    prodP_add _ (Half (k / n : ℝ) (fun i => (fun _ => (0 : ℝ)) i - b))]
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end AK
