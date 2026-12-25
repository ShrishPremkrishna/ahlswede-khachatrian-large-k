import AK.Main
import KSums.CoverAll

/-!
# Everything from `Closed`

The theorem for `3 k < n < 4 k` (`KSums.exactMinimum`, with its certificate) is put in here. What is left is `Closed` (`AK/Interface.lean`), the inequality for bits at
biases in `(1/3, 1/2)`; `AKAll.lean` puts in its proof. The first three theorems do not use it.
-/

namespace AK

open Finset hiding dens
open KSums

/-- **The star bound for `n ≥ 4 k`** and all large `k`, with equality only for full stars. -/
theorem starLarge : StarLarge := star_large KSums.exactMinimum

/-- **The exact minimum for `n = 3 k`** and every `k ≥ 1`. -/
theorem exactThree : ∀ k ≥ 1, ExactAt (3 * k) k := fun _ hk => exact_three hk rfl

/-- **Stability** for all kinds that satisfy `Q`. -/
theorem stable : Stability := by
  intro ε hε j₀
  obtain ⟨η, h0, K, H⟩ := stability (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)) (min_le_right _ _) j₀
  refine ⟨η, h0, K + 1, fun k hk n h1 h2 τ hj hQ J hJ x hx hc hm => ?_⟩
  have e := min_le_left ε (1 / 2)
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn : k ≤ n := by
    have : (k : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  refine H k (by omega) n (by nlinarith) (by nlinarith) τ hj hQ J hJ x hx hc ?_
  have s : (powersetCard k univ).filter (fun S : Finset (Fin n) => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ τ.R) = fam k τ.R J \ wins k x := by
    ext S; simp only [fam, wins, mem_filter, mem_sdiff]; tauto
  have d : dens k (fun S : Finset (Fin n) => ¬0 ≤ ∑ i ∈ S, x i ∧ #(S ∩ J) ∈ τ.R) = #(fam k τ.R J \ wins k x) / (n.choose k : ℝ) := by
    rw [← s]; unfold KSums.dens; congr!
  rw [d, div_le_iff₀ (choose_cast_pos hn)]; exact hm

/-- The inequality for bits with a uniform gap. -/
theorem bitGap_of (h : Closed) : BitGap := bitGap_of_closed h

/-- The exact minimum for `2 k < n < 4 k`. -/
theorem exactTwoFour_of (h : Closed) : ExactTwoFour := exactTwoFour KSums.exactMinimum (bitGap_of h)

/-- The largest families without a perfect fractional matching for `2 k < n < 3 k`. -/
theorem largestBelow_of (h : Closed) : LargestBelow := largestBelow (bitGap_of h)

/-- The conjecture of Ahlswede and Khachatrian for all large `k` and every `n`. -/
theorem akLarge_of (h : Closed) : AKLarge := akLarge KSums.exactMinimum (bitGap_of h)

end AK
