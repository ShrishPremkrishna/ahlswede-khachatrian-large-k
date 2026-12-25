import AK.Stable

/-!
# Fractions of the `k`-sets as sums of indicators
-/

namespace AK

open Finset hiding dens
open KSums

lemma dens_mul {n k : ℕ} (hk : k ≤ n) (A : Finset (Fin n) → Prop) : dens k A * n.choose k = ∑ S ∈ powersetCard k univ, chi A S := by
  classical
  rw [KSums.dens, div_mul_cancel₀ _ (choose_cast_pos hk).ne']
  simp only [chi]
  rw [sum_boole]

lemma chi_congr {ι : Type*} {P Q : Finset ι → Prop} {S T : Finset ι} (h : P S ↔ Q T) : chi P S = chi Q T := by
  unfold chi; by_cases hp : P S
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.2 hq)]

section
variable {n k : ℕ} {J : Finset (Fin n)}

/-- A sum over the `k`-sets by their pattern on `J`. -/
lemma split_patterns (hk : #J ≤ k) (hn : #J + k ≤ n) (F : Finset (Fin n) → ℝ) :
    ∑ S ∈ powersetCard k univ, F S = ∑ D ∈ J.powerset, lmean Jᶜ (k - #D) (fun S => F (D ∪ S)) * (n - #J).choose (k - #D) := by
  have c : #Jᶜ = n - #J := by rw [card_compl, Fintype.card_fin]
  rw [← union_compl J, sum_patterns J Jᶜ disjoint_compl_right hk]
  exact sum_congr rfl fun D _ => by rw [← c]; exact sum_eq_lmean (by omega) _

/-- One pattern is a part of the whole. -/
lemma pattern_le (hk : #J ≤ k) (hn : #J + k ≤ n) {D : Finset (Fin n)} (hD : D ⊆ J) (A P : Finset (Fin n) → Prop)
    (h : ∀ S ⊆ Jᶜ, A (D ∪ S) → P (D ∪ S)) :
    lmean Jᶜ (k - #D) (chi fun S => A (D ∪ S)) * (n - #J).choose (k - #D) ≤ dens k P * n.choose k := by
  rw [dens_mul (by omega), split_patterns hk hn]
  refine le_trans ?_ (single_le_sum (f := fun D => lmean Jᶜ (k - #D) (fun S => chi P (D ∪ S)) * ((n - #J).choose (k - #D) : ℝ))
    (fun D _ => mul_nonneg (lmean_nonneg fun S _ _ => chi_nonneg _ _) (Nat.cast_nonneg _)) (mem_powerset.2 hD))
  refine mul_le_mul_of_nonneg_right (lmean_mono fun S hS _ => ?_) (Nat.cast_nonneg _)
  unfold chi
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h S hS h1) h2
  · exact zero_le_one
  · exact le_rfl

lemma pat_union {D S : Finset (Fin n)} (hD : D ⊆ J) (hS : S ⊆ Jᶜ) : (D ∪ S) ∩ J = D := by
  rw [union_inter_distrib_right, inter_eq_left.2 hD, disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx => mem_compl.1 (hS hx)), union_empty]

end

end AK
