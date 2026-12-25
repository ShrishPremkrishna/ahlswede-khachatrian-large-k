import AK.Statement
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology

/-!
# Fractional matchings and signs

A family of `k`-sets has no perfect fractional matching exactly if some numbers of total 0 have negative sum on all its members.
-/

namespace AK

open Finset KSums

variable {n : ℕ}

/-- Numbers of total 0 that are negative on every member exclude a perfect fractional matching. -/
lemma not_matched (hn : 0 < n) {F : Finset (Finset (Fin n))} {x : Fin n → ℝ} (hx : ∑ i, x i = 0) (h : ∀ E ∈ F, ∑ i ∈ E, x i < 0) : ¬Matched F := by
  rintro ⟨w, w0, w1⟩
  have e : ∑ E ∈ F, w E * ∑ i ∈ E, x i = 0 := by
    have a : ∀ E ∈ F, w E * ∑ i ∈ E, x i = ∑ i, if i ∈ E then w E * x i else 0 := fun E _ => by
      rw [mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl a, sum_comm]
    have b : ∀ i ∈ (univ : Finset (Fin n)), ∑ E ∈ F, (if i ∈ E then w E * x i else 0) = x i := fun i _ => by
      rw [← sum_filter, ← sum_mul, w1 i, one_mul]
    rw [sum_congr rfl b, hx]
  have z : ∀ E ∈ F, w E * ∑ i ∈ E, x i = 0 :=
    (sum_eq_zero_iff_of_nonpos fun E hE => mul_nonpos_of_nonneg_of_nonpos (w0 E hE) (h E hE).le).1 e
  have := w1 ⟨0, hn⟩
  rw [sum_eq_zero fun E hE => ?_] at this
  · exact zero_ne_one this
  · have hE := (mem_filter.1 hE).1
    exact (mul_eq_zero.1 (z E hE)).resolve_right (h E hE).ne

/-- The converse, by separating a point from a convex polytope. -/
lemma exists_signs {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {F : Finset (Finset (Fin n))} (hF : F ⊆ powersetCard k univ) (h : ¬Matched F) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ ∀ E ∈ F, ∑ i ∈ E, x i < 0 := by
  classical
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  let v : Finset (Fin n) → (Fin n → ℝ) := fun E i => if i ∈ E then 1 else 0
  let c : Fin n → ℝ := fun _ => k / n
  have hc : c ∉ convexHull ℝ (v '' (F : Set (Finset (Fin n)))) := fun hc => by
    apply h
    rw [← Finset.coe_image, Finset.convexHull_eq] at hc
    obtain ⟨w, w0, w1, w2⟩ := hc
    have inj : ∀ E ∈ F, ∀ E' ∈ F, v E = v E' → E = E' := fun E _ E' _ h => by
      ext i; have := congrFun h i; simp only [v] at this; by_cases h1 : i ∈ E <;> by_cases h2 : i ∈ E' <;> simp_all
    refine ⟨fun E => n / k * w (v E), fun E hE => mul_nonneg (by positivity) (w0 _ (mem_image_of_mem v hE)), fun i => ?_⟩
    have a := congrFun w2 i
    rw [Finset.centerMass_eq_of_sum_1 _ _ w1, Finset.sum_apply, sum_image inj] at a
    simp only [id, Pi.smul_apply, smul_eq_mul, v, c, mul_ite, mul_one, mul_zero] at a
    rw [← sum_filter] at a
    rw [← mul_sum, a]; field_simp
  have cl : IsClosed (convexHull ℝ (v '' (F : Set (Finset (Fin n))))) := (Set.Finite.isCompact_convexHull ℝ (F.finite_toSet.image v)).isClosed
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) cl hc
  let y : Fin n → ℝ := fun i => f (Pi.single i 1)
  have fy : ∀ z : Fin n → ℝ, f z = ∑ i, z i * y i := fun z => by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (z i) = z i • (Pi.single i 1 : Fin n → ℝ) := by rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  refine ⟨fun i => y i - (∑ j, y j) / n, ?_, fun E hE => ?_⟩
  · rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
  · have a := h1 (v E) (subset_convexHull ℝ _ ⟨E, hE, rfl⟩)
    rw [fy] at a h2
    have b : ∑ i, v E i * y i = ∑ i ∈ E, y i := by simp [v]
    have d : ∑ i, c i * y i = k / n * ∑ i, y i := by rw [← mul_sum]
    rw [b] at a; rw [d] at h2
    rw [sum_sub_distrib, sum_const, (mem_powersetCard.1 (hF hE)).2, nsmul_eq_mul]
    have : (k : ℝ) * ((∑ j, y j) / n) = k / n * ∑ i, y i := by ring
    linarith

end AK
