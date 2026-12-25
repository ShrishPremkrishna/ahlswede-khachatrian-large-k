import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Conjecture 1 of Ahlswede and Khachatrian as printed

R. Ahlswede and L. H. Khachatrian, Cone dependence — a basic combinatorial concept (2003). A separate AI session, which wrote no other part of this proof, wrote these
definitions from the paper alone (pages 29, 30 and 33). They use mathlib only, nothing from `AK/Statement.lean`. `AK/PrintedProof.lean` derives
`Conj1 n k` for all large `k` and every `n > k` from `AK.akLargeAll`.
-/

open Finset

namespace Printed

/-- `V_k^n`: 0-1 vectors of length `n` and weight `k`, as real vectors. -/
def V (n k : ℕ) : Set (Fin n → ℝ) := {v | (∀ i, v i = 0 ∨ v i = 1) ∧ ∑ i, v i = k}

/-- `1^n` is cone independent of `A`: it is no linear combination of members of `A` with nonnegative coefficients. -/
def Indep {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ¬∃ (t : Finset (Fin n → ℝ)) (c : (Fin n → ℝ) → ℝ), (t : Set (Fin n → ℝ)) ⊆ A ∧ (∀ a ∈ t, 0 ≤ c a) ∧ ∑ a ∈ t, c a • a = fun _ => 1

/-- `|H_s|` by the formula of the paper, with `n_s = ⌈n s / k⌉ - 1`. -/
noncomputable def Hs (n k s : ℕ) : ℕ :=
  ∑ i ∈ range (k - s + 1), (⌈(n * s : ℝ) / k⌉₊ - 1).choose (s + i) * (n - (⌈(n * s : ℝ) / k⌉₊ - 1)).choose (k - s - i)

/-- Conjecture 1: `c_n(k,n)`, the largest cardinality of an `A ⊆ V_k^n` of which `1^n` is cone independent, is `max |H_s|`. -/
def Conj1 (n k : ℕ) : Prop :=
  (∀ A ⊆ V n k, Indep A → ∃ s, 1 ≤ s ∧ s ≤ k ∧ A.ncard ≤ Hs n k s) ∧
  ∃ A ⊆ V n k, Indep A ∧ (∃ s, 1 ≤ s ∧ s ≤ k ∧ A.ncard = Hs n k s) ∧ ∀ s, 1 ≤ s → s ≤ k → Hs n k s ≤ A.ncard

/-- Conjecture 1 for all large `k` and every `n > k`. -/
def Conj1Large : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, k < n → Conj1 n k

end Printed
