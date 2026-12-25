import KSums.Part14
import KSums.Near

/-!
# A sample reaches its mean

For sampling fractions in a compact part of `(0, 1)`, a uniform `a`-subset of a finite population has sum at least its mean with
probability at least a constant (`reach`). The proof: a bound for the fourth moment, as in Part 14 but for all fractions.
-/

namespace AK

open Finset Real KSums Layer

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma fourth {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (a : ℕ) (y : ι → ℝ) (h1 : ε * Fintype.card ι ≤ a) (h2 : a ≤ (1 - ε) * Fintype.card ι)
    (hy : ∑ i, y i = 0) (h2' : 2 ≤ Fintype.card ι) :
    lmean univ a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ 3 / (ε * (1 - ε)) * lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2) ^ 2 := by
  set N := Fintype.card ι
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast h2'
  have hN : (0 : ℝ) < N := by linarith
  have hu : #(univ : Finset ι) = N := rfl
  have ha' : (a : ℝ) ≤ N := by nlinarith
  have ha : a ≤ N := by exact_mod_cast ha'
  let X : Finset ι → ℝ := fun S => ∑ i ∈ S, y i
  set S2 := ∑ i, y i ^ 2
  have S0 : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
  set L := powersetCard a (univ : Finset ι)
  have hc : ∀ S ∈ L, ∑ j, ∑ l, (X S - X (sw j l S)) ^ 2 ≤ 4 * N * S2 := fun S hS => by
    have hcard := (mem_powersetCard.1 hS).2
    have q : ∀ i, mm i S = 0 ∨ mm i S = 1 := fun i => by unfold mm; split_ifs <;> simp
    have m : ∑ l, mm l S = a := by simp [mm, hcard]
    have m1 : ∑ l : ι, (1 : ℝ) = N := by simp [N]
    calc _ ≤ ∑ j, ∑ l, (2 * (y j ^ 2 * (mm j S - mm l S) ^ 2) + 2 * (y l ^ 2 * (mm l S - mm j S) ^ 2)) :=
          sum_le_sum fun j _ => sum_le_sum fun l _ => by
            rw [show X S - X (sw j l S) = _ from swap_diff y S j l]
            nlinarith [mul_nonneg (sq_nonneg (y j + y l)) (sq_nonneg (mm j S - mm l S))]
      _ = 4 * ∑ j, y j ^ 2 * ∑ l, (mm j S - mm l S) ^ 2 := by
          simp only [sum_add_distrib]
          rw [sum_comm (f := fun j l => 2 * (y l ^ 2 * (mm l S - mm j S) ^ 2))]
          simp only [mul_sum]; rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
      _ ≤ 4 * ∑ j, y j ^ 2 * N := by
          gcongr with j _
          have : ∑ l, (mm j S - mm l S) ^ 2 = mm j S * N + (1 - 2 * mm j S) * a := by
            rw [← m, ← m1, mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun l _ => by rcases q j with h | h <;> rcases q l with h' | h' <;> rw [h, h'] <;> norm_num
          have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
          rw [this]; rcases q j with h | h <;> rw [h] <;> linarith
      _ = _ := by rw [← sum_mul]; ring
  have h4 : 2 * N * ∑ S ∈ L, X S ^ 4 ≤ 3 / 2 * (4 * N * S2) * ∑ S ∈ L, X S ^ 2 := by
    calc 2 * N * ∑ S ∈ L, X S ^ 4 = ∑ S ∈ L, ∑ j, ∑ l, (X S - X (sw j l S)) * X S ^ 3 := by
          rw [mul_sum]
          refine sum_congr rfl fun S _ => ?_
          simp only [← sum_mul]
          rw [show ∑ j, ∑ l, (X S - X (sw j l S)) = 2 * N * X S from swap_sum hy S]; ring
      _ = ∑ j, ∑ l, ∑ S ∈ L, (X S - X (sw j l S)) * X S ^ 3 := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
      _ ≤ ∑ j, ∑ l, ∑ S ∈ L, 3 / 2 * ((X S - X (sw j l S)) ^ 2 * X S ^ 2) := by
          refine sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
          have r1 := sum_sw a j l fun S => (X S - X (sw j l S)) * X S ^ 3
          have r2 := sum_sw a j l fun S => 3 / 2 * ((X S - X (sw j l S)) ^ 2 * X S ^ 2)
          simp only [sw_sw] at r1 r2
          have : ∑ S ∈ L, ((X S - X (sw j l S)) * X S ^ 3 + (X (sw j l S) - X S) * X (sw j l S) ^ 3) ≤
              ∑ S ∈ L, (3 / 2 * ((X S - X (sw j l S)) ^ 2 * X S ^ 2) + 3 / 2 * ((X (sw j l S) - X S) ^ 2 * X (sw j l S) ^ 2)) :=
            sum_le_sum fun S _ => by
              nlinarith [mul_nonneg (sq_nonneg (X S - X (sw j l S))) (sq_nonneg (X S - X (sw j l S)))]
          rw [sum_add_distrib, sum_add_distrib, r1, r2] at this
          linarith
      _ = 3 / 2 * ∑ S ∈ L, (∑ j, ∑ l, (X S - X (sw j l S)) ^ 2) * X S ^ 2 := by
          simp only [← mul_sum]; congr 1
          rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
          exact sum_congr rfl fun S _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by rw [sum_mul]
      _ ≤ 3 / 2 * ∑ S ∈ L, (4 * N * S2) * X S ^ 2 := by
          gcongr with S hS; exact hc S hS
      _ = _ := by rw [← mul_sum]; ring
  have cp : (0 : ℝ) < N.choose a := choose_cast_pos ha
  have v := var_lin (Ω := univ) (a := a) hy ha h2'
  rw [hu] at v
  set E2 := lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2)
  have E0 : 0 ≤ E2 := lmean_nonneg fun _ _ _ => sq_nonneg _
  have e0 : 0 < ε * (1 - ε) := mul_pos hε (by linarith)
  have s2 : ε * (1 - ε) * S2 ≤ E2 := by
    rw [v]
    refine mul_le_mul_of_nonneg_right ?_ S0
    rw [le_div_iff₀ (mul_pos hN (by linarith))]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg e0.le hN.le]
  have e4 : lmean univ a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ 3 * S2 * E2 := by
    change (∑ S ∈ L, X S ^ 4) / N.choose a ≤ 3 * S2 * ((∑ S ∈ L, X S ^ 2) / N.choose a)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right cp]
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 2 * N)
    linarith
  refine e4.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ e0]
  nlinarith [mul_le_mul_of_nonneg_right s2 E0]

/-- A lower bound for the indicator of `x ≥ 0` by a polynomial. -/
lemma poly {C x : ℝ} (hC : 4 ≤ C) : (C * x + x ^ 2 - x ^ 4 / (2 * C)) / (3 * C ^ 2) ≤ if 0 ≤ x then 1 else 0 := by
  have C0 : 0 < C := by linarith
  split_ifs with h
  · rw [div_le_one (by positivity)]
    rcases le_total x C with h' | h'
    · have : 0 ≤ x ^ 4 / (2 * C) := by positivity
      nlinarith
    · have : 2 * x ^ 2 ≤ x ^ 4 / (2 * C) := by
        rw [le_div_iff₀ (by positivity)]
        have : 4 * C ≤ x ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
      nlinarith
  · push Not at h
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    rcases le_total (-C) x with h' | h'
    · have : 0 ≤ x ^ 4 / (2 * C) := by positivity
      nlinarith
    · have : 2 * x ^ 2 ≤ x ^ 4 / (2 * C) := by
        rw [le_div_iff₀ (by positivity)]
        have : 4 * C ≤ x ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
      nlinarith

lemma reach_univ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (a : ℕ) (y : ι → ℝ) (h1 : ε * Fintype.card ι ≤ a) (h2 : a ≤ (1 - ε) * Fintype.card ι)
    (hy : ∑ i, y i = 0) (h2' : 2 ≤ Fintype.card ι) : 1 / (6 * (3 / (ε * (1 - ε))) ^ 2) ≤ lmean univ a (chi fun S => 0 ≤ ∑ i ∈ S, y i) := by
  have F := fourth hε hε' a y h1 h2 hy h2'
  set C := 3 / (ε * (1 - ε))
  have e0 : 0 < ε * (1 - ε) := mul_pos hε (by linarith)
  have hC : 4 ≤ C := by rw [le_div_iff₀ e0]; nlinarith [sq_nonneg (ε - 1 / 2)]
  have N0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have ha : a ≤ #(univ : Finset ι) := by
    have : (a : ℝ) ≤ Fintype.card ι := by nlinarith
    exact_mod_cast this
  have mz : lmean univ a (fun S => ∑ i ∈ S, y i) = 0 := by rw [mean_lin y ha, hy, mul_zero]
  set v := lmean univ a (fun S => (∑ i ∈ S, y i) ^ 2)
  have v0 : 0 ≤ v := lmean_nonneg fun _ _ _ => sq_nonneg _
  have b1 : 1 / (6 * C ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  rcases v0.eq_or_lt with z | z
  · -- all sums are 0
    refine b1.trans ?_
    rw [← lmean_const ha (1 : ℝ)]
    refine lmean_mono fun S hS hc => ?_
    have h := (div_eq_zero_iff.1 z.symm).resolve_right (choose_cast_pos ha).ne'
    have := (sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg (∑ i ∈ S, y i)).1 h S (mem_powersetCard.2 ⟨hS, hc⟩)
    have : ∑ i ∈ S, y i = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
    simp [chi, this]
  · set σ := √v
    have s0 : 0 < σ := sqrt_pos.2 z
    have ss : σ ^ 2 = v := sq_sqrt v0
    have pt : lmean univ a (fun S => (1 / (3 * C ^ 2)) * (C / σ * ∑ i ∈ S, y i + (1 / v * (∑ i ∈ S, y i) ^ 2 + -(1 / (2 * C * v ^ 2)) * (∑ i ∈ S, y i) ^ 4))) ≤
        lmean univ a (chi fun S => 0 ≤ ∑ i ∈ S, y i) := lmean_mono fun S _ _ => by
      have p := poly (x := (∑ i ∈ S, y i) / σ) hC
      have e : (0 ≤ (∑ i ∈ S, y i) / σ) = (0 ≤ ∑ i ∈ S, y i) := propext ⟨fun h => by have := mul_nonneg h s0.le; rwa [div_mul_cancel₀ _ s0.ne'] at this, fun h => div_nonneg h s0.le⟩
      simp only [e] at p
      refine le_trans (le_of_eq ?_) (p.trans (le_of_eq (by unfold chi; congr)))
      rw [← ss]; field_simp; ring
    rw [lmean_mul, lmean_add, lmean_add, lmean_mul, lmean_mul, lmean_mul, mz] at pt
    refine le_trans ?_ pt
    have C0 : 0 < C := by linarith
    have k1 : 1 / v * v = 1 := by field_simp
    have k2 : 1 / (2 * C * v ^ 2) * lmean univ a (fun S => (∑ i ∈ S, y i) ^ 4) ≤ 1 / 2 := by
      calc _ ≤ 1 / (2 * C * v ^ 2) * (C * v ^ 2) := by gcongr
        _ = _ := by field_simp
    calc 1 / (6 * C ^ 2) = 1 / (3 * C ^ 2) * (1 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; change _ ≤ C / σ * 0 + (1 / v * v + _); rw [k1]; linarith

end

/-- **A sample reaches its mean** with probability at least a constant that depends on the range of the sampling fraction only. -/
theorem reach {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∃ h > 0, ∀ {ι : Type} [DecidableEq ι] (Ω : Finset ι) (a : ℕ) (y : ι → ℝ), 2 ≤ #Ω →
    ε * #Ω ≤ a → a ≤ (1 - ε) * #Ω → h ≤ lmean Ω a (chi fun S => a / #Ω * ∑ i ∈ Ω, y i ≤ ∑ i ∈ S, y i) := by
  have e0 : 0 < ε * (1 - ε) := mul_pos hε (by linarith)
  refine ⟨1 / (6 * (3 / (ε * (1 - ε))) ^ 2), by positivity, fun {ι} _ Ω a y hN h1 h2 => ?_⟩
  let e : {x // x ∈ Ω} ↪ ι := Function.Embedding.subtype _
  have he : (univ : Finset {x // x ∈ Ω}).map e = Ω := by ext x; simp [e]
  have hc : Fintype.card {x // x ∈ Ω} = #Ω := Fintype.card_coe Ω
  have N0 : (0 : ℝ) < #Ω := by exact_mod_cast (by omega : 0 < #Ω)
  set μ := (∑ i ∈ Ω, y i) / #Ω
  have s : ∑ i : {x // x ∈ Ω}, y i = ∑ i ∈ Ω, y i := sum_coe_sort Ω y
  have r := reach_univ hε hε' a (fun i : {x // x ∈ Ω} => y i - μ) (by rwa [hc]) (by rwa [hc])
    (by rw [sum_sub_distrib, s, sum_const, card_univ, hc, nsmul_eq_mul]; simp only [μ]; field_simp; ring) (by rwa [hc])
  refine r.trans (le_of_eq ?_)
  conv_rhs => rw [← he, lmean_map]
  refine lmean_congr fun S _ hS => ?_
  have : (0 ≤ ∑ i ∈ S, (y i - μ)) ↔ (a / #Ω * ∑ i ∈ Ω, y i ≤ ∑ i ∈ S.map e, y i) := by
    rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul, sum_map, show (a : ℝ) / #Ω * ∑ i ∈ Ω, y i = a * μ by simp only [μ]; ring, sub_nonneg]; rfl
  unfold chi; simp only [this, he]

end AK
