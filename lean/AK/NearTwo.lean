import AK.Dens
import AK.Kinds

/-!
# Near `n = 2 k`

The stability theorem needs `n ≥ (2 + ε) k`. Here `2 k < n ≤ (2 + 10⁻⁷) k`, and the family is that of the `k`-sets that avoid two points. If a
`k`-set `S` off the two points loses, then almost all of what is left, less than `(1 + 10⁻⁷) k` numbers of large sum, wins with either of the two.
-/

namespace AK

open Finset hiding dens
open Real KSums

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma below_univ (a : ℕ) (y : ι → ℝ) (hN : 2 ≤ Fintype.card ι) (h1 : 1 / 4 * Fintype.card ι ≤ (a : ℝ)) (h2 : (a : ℝ) ≤ 3 / 4 * Fintype.card ι)
    (hy : ∑ i, y i = 0) (s : ℝ) (s0 : 0 ≤ s) (hs : s ^ 2 * 4096 ≤ lmean univ a fun S => (∑ i ∈ S, y i) ^ 2) :
    1 / 4000 ≤ lmean univ a (chi fun S => ∑ i ∈ S, y i ≤ -s) := by
  have F := fourth (ε := 1 / 4) (by norm_num) (by norm_num) a y h1 (by linarith) hy hN
  rw [show (3 : ℝ) / (1 / 4 * (1 - 1 / 4)) = 16 by norm_num] at F
  have ha : a ≤ #(univ : Finset ι) := by
    have : (a : ℝ) ≤ Fintype.card ι := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]
    exact_mod_cast this
  have mz : lmean univ a (fun S => ∑ i ∈ S, y i) = 0 := by rw [mean_lin y ha, hy, mul_zero]
  set v := lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2)
  have v0 : 0 ≤ v := lmean_nonneg fun _ _ _ => sq_nonneg _
  rcases v0.eq_or_lt with z | z
  · have sz : s = 0 := by rw [← z] at hs; nlinarith
    refine (by norm_num : (1 : ℝ) / 4000 ≤ 1).trans ?_
    rw [← lmean_const ha (1 : ℝ)]
    refine lmean_mono fun S hS hc => ?_
    have h := (div_eq_zero_iff.1 z.symm).resolve_right (choose_cast_pos ha).ne'
    have := (sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg (∑ i ∈ S, y i)).1 h S (mem_powersetCard.2 ⟨hS, hc⟩)
    have : ∑ i ∈ S, y i = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
    simp [chi, this, sz]
  · set σ := √v
    have q0 : 0 < σ := sqrt_pos.2 z
    have ss : σ ^ 2 = v := sq_sqrt v0
    have sσ : s ≤ σ / 64 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, ss]; linarith
    have pt : lmean univ a (fun S => -(1 / 3000) + (1 / 768) * (-(16 / σ) * ∑ i ∈ S, y i + (1 / v * (∑ i ∈ S, y i) ^ 2 + -(1 / (32 * v ^ 2)) * (∑ i ∈ S, y i) ^ 4))) ≤
        lmean univ a (chi fun S => ∑ i ∈ S, y i ≤ -s) := lmean_mono fun S _ _ => by
      obtain ⟨x, hx⟩ : ∃ x, x = -(∑ i ∈ S, y i) / σ := ⟨_, rfl⟩
      have p := poly (x := x) (C := 16) (by norm_num)
      have e : -(1 / 3000) + (1 / 768) * (-(16 / σ) * ∑ i ∈ S, y i + (1 / v * (∑ i ∈ S, y i) ^ 2 + -(1 / (32 * v ^ 2)) * (∑ i ∈ S, y i) ^ 4)) =
          -(1 / 3000) + (16 * x + x ^ 2 - x ^ 4 / (2 * 16)) / (3 * 16 ^ 2) := by
        rw [hx, ← ss]; field_simp; ring
      rw [e]
      have hxs : -(∑ i ∈ S, y i) = x * σ := by rw [hx]; field_simp
      by_cases hc : ∑ i ∈ S, y i ≤ -s
      · simp only [chi, hc, ite_true]
        have : (if 0 ≤ x then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        linarith
      · simp only [chi, hc, ite_false]
        have hx1 : x < 1 / 64 := by
          push Not at hc
          have : x * σ < 1 / 64 * σ := by linarith
          exact lt_of_mul_lt_mul_right this q0.le
        rcases le_total 0 x with h | h
        · have : 0 ≤ x ^ 4 / (2 * 16) := by positivity
          rw [neg_add_nonpos_iff, div_le_iff₀ (by norm_num)]
          nlinarith
        · rcases h.eq_or_lt with h | h
          · rw [h]; norm_num
          · rw [ite_eq_right (not_le.2 h)] at p; linarith
    rw [lmean_add, lmean_const ha, lmean_mul, lmean_add, lmean_add, lmean_mul, lmean_mul, lmean_mul, mz] at pt
    refine le_trans ?_ pt
    have k1 : 1 / v * v = 1 := by field_simp
    have k2 : 1 / (32 * v ^ 2) * lmean univ a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ 1 / 2 := by
      calc _ ≤ 1 / (32 * v ^ 2) * (16 * v ^ 2) := by gcongr
        _ = _ := by field_simp; norm_num
    change _ ≤ -(1 / 3000) + 1 / 768 * (-(16 / σ) * 0 + (1 / v * v + _))
    rw [k1]; linarith

end

variable {ι : Type} [DecidableEq ι]

/-- A sample is below its mean by a constant times its standard deviation with probability at least a constant, for sampling fractions in
`[1/4, 3/4]`. -/
lemma below_mean (Ω : Finset ι) (a : ℕ) (y : ι → ℝ) (hN : 2 ≤ #Ω) (h1 : 1 / 4 * #Ω ≤ (a : ℝ)) (h2 : (a : ℝ) ≤ 3 / 4 * #Ω)
    (s : ℝ) (s0 : 0 ≤ s) (hs : s ^ 2 * 4096 ≤ lmean Ω a fun S => (∑ i ∈ S, y i - a / #Ω * ∑ i ∈ Ω, y i) ^ 2) :
    1 / 4000 ≤ lmean Ω a (chi fun S => ∑ i ∈ S, y i ≤ a / #Ω * ∑ i ∈ Ω, y i - s) := by
  let e : {x // x ∈ Ω} ↪ ι := Function.Embedding.subtype _
  have he : (univ : Finset {x // x ∈ Ω}).map e = Ω := by ext x; simp [e]
  have hc : Fintype.card {x // x ∈ Ω} = #Ω := Fintype.card_coe Ω
  have N0 : (0 : ℝ) < #Ω := by exact_mod_cast (by omega : 0 < #Ω)
  set μ := (∑ i ∈ Ω, y i) / #Ω
  have t : ∑ i : {x // x ∈ Ω}, y i = ∑ i ∈ Ω, y i := sum_coe_sort Ω y
  have key : ∀ S : Finset {x // x ∈ Ω}, #S = a → ∑ i ∈ S, (y i - μ) = ∑ i ∈ S.map e, y i - a / #Ω * ∑ i ∈ Ω, y i := fun S hS => by
    rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul, sum_map, show (a : ℝ) / #Ω * ∑ i ∈ Ω, y i = a * μ by simp only [μ]; ring]; rfl
  have r := below_univ a (fun i : {x // x ∈ Ω} => y i - μ) (by rwa [hc]) (by rwa [hc]) (by rwa [hc])
    (by rw [sum_sub_distrib, t, sum_const, card_univ, hc, nsmul_eq_mul]; simp only [μ]; field_simp; ring) s s0 (by
      refine hs.trans (le_of_eq ?_)
      conv_lhs => rw [← he, lmean_map]
      exact lmean_congr fun S _ hS => by rw [key S hS, he])
  refine r.trans (le_of_eq ?_)
  conv_rhs => rw [← he, lmean_map]
  refine lmean_congr fun S _ hS => ?_
  have : (∑ i ∈ S, (y i - μ) ≤ -s) ↔ (∑ i ∈ S.map e, y i ≤ a / #Ω * ∑ i ∈ Ω, y i - s) := by
    rw [key S hS]; constructor <;> intro h <;> linarith
  unfold chi; simp only [this, he]

/-- The variance of a sample sum. -/
lemma var_eq {Ω : Finset ι} {a : ℕ} (y : ι → ℝ) (h : a ≤ #Ω) (h2 : 2 ≤ #Ω) :
    lmean Ω a (fun S => (∑ i ∈ S, y i - a / #Ω * ∑ i ∈ Ω, y i) ^ 2) = a * (#Ω - a) / (#Ω * (#Ω - 1)) * ∑ i ∈ Ω, (y i - (∑ i ∈ Ω, y i) / #Ω) ^ 2 := by
  have n0 : (2 : ℝ) ≤ #Ω := by exact_mod_cast h2
  set μ := (∑ i ∈ Ω, y i) / #Ω with hμ
  have hs : ∑ i ∈ Ω, y i = #Ω * μ := by rw [hμ]; field_simp
  have h0 : ∑ i ∈ Ω, (y i - μ) = 0 := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hs, sub_self]
  rw [← var_lin h0 h h2]
  exact lmean_congr fun S _ hS => by rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul, hμ]; ring

end AK
