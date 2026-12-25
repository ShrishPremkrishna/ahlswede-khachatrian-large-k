import AK.LowBox
import AK.Approx
import AK.Many
import AK.Stability
import AK.Kinds
import KSums.Part18

/-!
# The star bound for `n ≥ 4 k` and large `k`, from the exact minimum for `3 k < n < 4 k`

* For `4 k ≤ n ≤ 25 k / 6` it comes from the inequality for bits at biases in `[.24, 1/4]` (`AK/LowBox`), one shift of the numbers, and the stability theorem.
* For larger `n` it goes up from `n - k` (`star_step`): the first step uses the published theorem for `19 k / 6 ≤ n < 4 k`, where a star has fewer members than the
  family avoiding three points.

So for large `k` no theorem from outside is needed. For all `k` and `n ≥ 4 k` the star bound is a theorem of L. Fan and Y. Chen (arXiv:2611.41040); the step is
due to Manickam and Miklós. The case of equality goes the same way (`exact_step`).
-/

namespace AK

open Finset hiding dens
open Real KSums

lemma StarExact.bound {n k : ℕ} (h : StarExact n k) : StarBound n k := fun x hx => (h x hx).1

/-! ### Just above `4 k` -/

theorem star_near : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 4 * k ≤ n → 6 * n ≤ 25 * k → StarExact n k := by
  obtain ⟨η, e0, K₁, H1⟩ := stability (ε := 1 / 10) (by norm_num) (by norm_num) 1
  obtain ⟨γ, g0, G⟩ := low_gap (δ := η / 2) (by linarith)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (η / 2) (γ / 2) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; exact lt_min (by linarith) (by linarith)
  have ε1 : ε ≤ η / 2 := by rw [hε]; exact min_le_left _ _
  have ε2 : ε ≤ γ / 2 := by rw [hε]; exact min_le_right _ _
  obtain ⟨K₂, H2⟩ := approx ε0
  refine ⟨K₁ + K₂ + 1, fun k hk n h4 h5 => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h4R : (4 * k : ℝ) ≤ n := by exact_mod_cast h4
  have h5R : (6 * n : ℝ) ≤ 25 * k := by exact_mod_cast h5
  have p1 : 6 / 25 ≤ (k / n : ℝ) := by rw [le_div_iff₀ n0]; linarith
  have p2 : (k / n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ n0]; linarith
  have p0 : 0 ≤ (k / n : ℝ) := by linarith
  have C0 : (0 : ℝ) < n.choose k := choose_cast_pos (by omega)
  -- total zero
  have zero : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(wins k x) ≤ (n - 1).choose (k - 1) → ∃ i, wins k x = KSums.star k i := fun x hx hc => by
    obtain ⟨b, hb⟩ := H2 k (by omega) n (by omega) (by omega) x hx
    have t := (hb ∅ {0} (by simp)).1
    simp only [inter_empty, card_empty, mem_singleton, and_true] at t
    rw [dens_wins] at t
    have f : (#(wins k x) : ℝ) / n.choose k ≤ k / n := by
      rw [div_le_iff₀ C0, ← part18.starFrac k n (by omega) (by omega)]; exact_mod_cast hc
    have near : pr (k / n : ℝ) (List.ofFn fun i => x i - b) 0 < k / n + γ := by
      rw [← part10.total]; linarith [(abs_le.1 t).1]
    obtain ⟨w, r, hp, hw⟩ := G _ p1 p2 _ near
    obtain ⟨i, -, hi⟩ := part10.one (k / n : ℝ) n _ w r hp
    refine ⟨i, ?_⟩
    have pat : ∀ S : Finset (Fin n), #(S ∩ {i}) ∈ kS.R ↔ i ∈ S := fun S => by by_cases h : i ∈ S <;> simp [kS, h]
    have e : KSums.star k i = fam k kS.R {i} := by unfold KSums.star fam; exact filter_congr fun S _ => (pat S).symm
    rw [e]
    refine H1 k (by omega) n (by linarith) (by linarith) kS le_rfl (Q_S (by omega)) {i} rfl x hx.ge ?_ ?_
    · rw [← e, part18.cardStar k n i (by omega)]; exact hc
    · have s := (abs_le.1 (hb {i} kS.R (by simp)).2).2
      simp only [pat] at s ⊢
      rw [hi] at s
      have : (k / n : ℝ) * (1 - pr (k / n : ℝ) r ((1 - k / n) * w)) ≤ 1 * (η / 2) :=
        mul_le_mul (by linarith) (by linarith) (sub_nonneg.2 (pr_le_one p0 (by linarith) r _)) zero_le_one
      linarith
  -- any nonnegative total
  intro x hx
  have sub : wins k (cen x) ⊆ wins k x := fun S hS => by
    unfold wins at hS ⊢
    rw [mem_filter] at hS ⊢
    exact ⟨hS.1, hS.2.trans (sum_le_sum fun i _ => cen_le hx i)⟩
  have key : #(wins k x) ≤ (n - 1).choose (k - 1) → #(wins k x) = (n - 1).choose (k - 1) ∧ ∃ i, wins k x = KSums.star k i := fun hc => by
    obtain ⟨i, e⟩ := zero (cen x) (sum_cen (by omega) x) ((card_le_card sub).trans hc)
    have c := part18.cardStar k n i (by omega)
    have e2 := eq_of_subset_of_card_le sub (by rw [e, c]; exact hc)
    exact ⟨by rw [← e2, e, c], i, e2 ▸ e⟩
  refine ⟨?_, fun h => (key h.le).2⟩
  by_contra hlt
  exact hlt (key (not_le.1 hlt).le).1.ge

/-! ### Below `4 k` -/

lemma star_small {n k : ℕ} (hk : 100 ≤ k) (h : 19 * k ≤ 6 * n) : (n - 1).choose (k - 1) < (n - 3).choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e := triple_eq (k := k) (m := m) (by omega)
  have c : (0 : ℝ) < (m + 3).choose k := choose_cast_pos (by omega)
  have s := star_frac (k := k) (n := m + 3) (by omega) (by omega)
  simp only [Nat.add_sub_cancel]
  have hR : (19 * k : ℝ) ≤ 6 * (m + 3) := by exact_mod_cast h
  have kR : (100 : ℝ) ≤ k := by exact_mod_cast hk
  -- the inequality of Hartke and Stolee with room
  have key : (k : ℝ) * (m + 2) * (m + 1) < (m + 3 - k) * (m + 2 - k) * (m + 1 - k) := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m + 3 - k := ⟨_, rfl⟩
    have u1 : (k : ℝ) ≤ 6 / 13 * u := by linarith
    have u0 : (216 : ℝ) ≤ u := by linarith
    have v1 : (k : ℝ) * (m + 2) ≤ 6 / 13 * u * (19 / 13 * u) := mul_le_mul u1 (by linarith) (by linarith) (by linarith)
    have v2 : (k : ℝ) * (m + 2) * (m + 1) ≤ 6 / 13 * u * (19 / 13 * u) * (19 / 13 * u) := mul_le_mul v1 (by linarith) (by linarith) (by positivity)
    rw [← hu, show (m + 2 - k : ℝ) = u - 1 by linarith, show (m + 1 - k : ℝ) = u - 2 by linarith]
    have v3 : 0 ≤ (u - 216) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
    nlinarith
  have : ((m + 3 - 1).choose (k - 1) : ℝ) < m.choose k := by
    rw [s]; push_cast
    have p : (0 : ℝ) < (m + 3) * (m + 2) * (m + 1) := by positivity
    refine lt_of_mul_lt_mul_left ?_ p.le
    rw [e]
    calc ((m : ℝ) + 3) * (m + 2) * (m + 1) * (k / (m + 3) * (m + 3).choose k) = k * (m + 2) * (m + 1) * (m + 3).choose k := by field_simp
      _ < _ := mul_lt_mul_of_pos_right key c
  exact_mod_cast this

/-- From the published theorem: for `19 k / 6 ≤ n < 4 k` a star is smaller than a family avoiding three points. -/
lemma star_below (hA : ExactMinimum (1 / 3)) : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 19 * k ≤ 6 * n → n < 4 * k → StarExact n k := by
  obtain ⟨K, H⟩ := hA
  refine ⟨K + 100, fun k hk n h1 h2 x hx => ?_⟩
  have lt := star_small (by omega) h1
  have hm : minCount n k = (n - 1).choose (k - 1) := min_eq_left lt.le
  obtain ⟨-, -, H⟩ := H k (by omega) n h2 (by have : (3 * k : ℝ) < n := by exact_mod_cast (by omega : 3 * k < n)
                                              linarith)
  obtain ⟨a, b⟩ := H x hx
  rw [hm] at a b
  refine ⟨a, fun h => ?_⟩
  rcases b h with b | ⟨J, hJ, e⟩
  · exact b
  · rw [e, part18.cardAvoid k n J hJ] at h; omega

/-! ### One step up, with equality -/

/-- The star bound with equality for the numbers on a subset of the indices. -/
lemma exact_on {n m k : ℕ} (h : StarExact m k) {Ω : Finset (Fin n)} (hΩ : #Ω = m) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i ∈ Ω, x i)
    (hc : #((powersetCard k Ω).filter fun S => 0 ≤ ∑ i ∈ S, x i) = (m - 1).choose (k - 1)) :
    ∃ j ∈ Ω, ∀ S ⊆ Ω, #S = k → (0 ≤ ∑ i ∈ S, x i ↔ j ∈ S) := by
  have hm : univ.map (Ω.orderEmbOfFin hΩ).toEmbedding = Ω := by simp
  have e : ((powersetCard k Ω).filter fun S => 0 ≤ ∑ i ∈ S, x i) = (wins k fun i => x (Ω.orderEmbOfFin hΩ i)).map (mapEmbedding (Ω.orderEmbOfFin hΩ).toEmbedding).toEmbedding := by
    ext S
    simp only [mem_filter, mem_powersetCard, mem_map, wins, subset_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      rw [← hm] at a
      obtain ⟨T, -, rfl⟩ := subset_map_iff.1 a
      exact ⟨T, ⟨by rwa [card_map] at b, by rwa [sum_map] at c⟩, rfl⟩
    · rintro ⟨T, ⟨a, b⟩, rfl⟩
      refine ⟨⟨?_, by simpa using a⟩, by simpa using b⟩
      nth_rw 2 [← hm]; exact map_subset_map.2 (subset_univ T)
  rw [e, card_map] at hc
  obtain ⟨i, hi⟩ := (h _ (by rw [← hm, sum_map] at hx; exact hx)).2 hc
  refine ⟨Ω.orderEmbOfFin hΩ i, orderEmbOfFin_mem _ _ _, fun S hS cS => ?_⟩
  rw [← hm] at hS
  obtain ⟨T, -, rfl⟩ := subset_map_iff.1 hS
  have : T ∈ (wins k fun i => x (Ω.orderEmbOfFin hΩ i)) ↔ T ∈ KSums.star k i := by rw [hi]
  rw [card_map] at cS
  simp only [wins, KSums.star, mem_filter, mem_powersetCard, subset_univ, true_and, cS] at this
  rw [sum_map]
  refine this.trans ?_
  exact (mem_map' (Ω.orderEmbOfFin hΩ).toEmbedding).symm

/-- If the number of winning sets is that of a star, then the count of `star_step` is sharp: no two winning sets are disjoint, and each losing set is disjoint from
no more winning sets than it has to be. -/
lemma step_sharp {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h : StarBound (n - k) k) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i)
    (hc : #(wins k x) = (n - 1).choose (k - 1)) :
    (∀ U ∈ wins k x, ∀ V ∈ wins k x, ¬Disjoint U V) ∧ ∀ U : Finset (Fin n), #U = k → ∑ i ∈ U, x i < 0 →
      #((powersetCard k Uᶜ).filter fun S => 0 ≤ ∑ i ∈ S, x i) = (n - k - 1).choose (k - 1) := by
  classical
  set W := wins k x with hW
  set P := powersetCard k (univ : Finset (Fin n)) with hP
  set c := (n - k - 1).choose (k - 1) with hc'
  let D : Finset (Fin n) → ℕ := fun U => #(W.filter fun V => Disjoint U V)
  have sub : W ⊆ P := filter_subset _ _
  have cP : #P = n.choose k := by rw [hP, card_powersetCard, card_univ, Fintype.card_fin]
  have same : ∀ U : Finset (Fin n), (powersetCard k Uᶜ).filter (fun S => 0 ≤ ∑ i ∈ S, x i) = W.filter fun V => Disjoint U V := fun U => by
    ext V
    simp only [hW, wins, mem_filter, mem_powersetCard, subset_univ, true_and]
    rw [show V ⊆ Uᶜ ↔ Disjoint U V from by rw [disjoint_comm]; exact (disjoint_left.trans ⟨fun h a ha => mem_compl.2 (h ha), fun h a ha => mem_compl.1 (h ha)⟩).symm]
    tauto
  have lo : ∀ U ∈ P \ W, c ≤ D U := fun U hU => by
    obtain ⟨a, b⟩ := mem_sdiff.1 hU
    have cU := (mem_powersetCard.1 a).2
    have neg : ∑ i ∈ U, x i < 0 := by
      by_contra hc; exact b (mem_filter.2 ⟨a, not_lt.1 hc⟩)
    have pos : 0 ≤ ∑ i ∈ Uᶜ, x i := by have := sum_add_sum_compl U x; linarith
    have := star_on h (by rw [card_compl, cU, Fintype.card_fin]) x pos
    rwa [same U] at this
  have all : ∑ U ∈ P, D U = #W * (n - k).choose k := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun U V => Disjoint U V)).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun V hV => ?_
    have cV := (mem_powersetCard.1 (sub hV)).2
    have : #(powersetCard k Vᶜ) = (n - k).choose k := by rw [card_powersetCard, card_compl, cV, Fintype.card_fin]
    rw [← this]
    refine congrArg card ?_
    ext U
    simp only [bipartiteBelow, mem_filter, hP, mem_powersetCard, subset_univ, true_and]
    rw [and_comm]
    exact and_congr_left' (disjoint_left.trans ⟨fun h a ha => mem_compl.2 (h ha), fun h a ha => mem_compl.1 (h ha)⟩)
  have e1 : #(P \ W) + #W = n.choose k := by rw [← cP]; exact card_sdiff_add_card_eq_card sub
  have e2 : ∑ U ∈ P \ W, D U + ∑ U ∈ W, D U = #W * (n - k).choose k := by rw [sum_sdiff sub]; exact all
  have e3 : #(P \ W) * c = #W * (n - k).choose k := by
    clear_value W P
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + (j + 1) := ⟨n - (j + 1) - 1, by omega⟩
    have b1 := Nat.add_one_mul_choose_eq m j
    have b2 := Nat.add_one_mul_choose_eq (m + 1 + j) j
    simp only [show m + 1 + (j + 1) - (j + 1) = m + 1 by omega, show m + 1 - 1 = m by omega, show j + 1 - 1 = j by omega,
      show m + 1 + (j + 1) - 1 = m + 1 + j by omega] at hc hc' ⊢
    replace e1 : #(P \ W) + #W = (m + 1 + j + 1).choose (j + 1) := e1
    generalize #(P \ W) = l at *
    generalize #W = w at *
    rw [← hc, ← e1] at b2
    have s1 : l * (j + 1) = w * (m + 1) := by nlinarith
    refine Nat.eq_of_mul_eq_mul_right (Nat.add_one_pos j) ?_
    calc l * c * (j + 1) = l * (j + 1) * m.choose j := by rw [hc']; ring
      _ = w * ((m + 1) * m.choose j) := by rw [s1]; ring
      _ = _ := by rw [b1]; ring
  have e4 : #(P \ W) * c ≤ ∑ U ∈ P \ W, D U := by rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ lo
  constructor
  · intro U hU V hV hd
    have z : ∑ U ∈ W, D U = 0 := by omega
    have := (sum_eq_zero_iff.1 z) U hU
    exact absurd (mem_filter.2 ⟨hV, hd⟩) (by rw [card_eq_zero.1 this]; exact notMem_empty _)
  · intro U cU neg
    have hU : U ∈ P \ W := mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, cU⟩, fun h => absurd (mem_filter.1 h).2 (not_le.2 neg)⟩
    have z : ∑ U ∈ P \ W, D U = ∑ U ∈ P \ W, c := by rw [sum_const, smul_eq_mul]; omega
    rw [same U]
    exact ((sum_eq_sum_iff_of_le lo).1 z.symm U hU).symm

/-- **One step up, with equality.** -/
theorem exact_step {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n) (h : StarExact (n - k) k) : StarExact n k := by
  classical
  intro x hx
  refine ⟨star_step hk (by omega) h.bound x hx, fun hc => ?_⟩
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, -, top⟩ := exists_max_image univ x ne
  obtain ⟨A, hA, bot⟩ := exists_min_image (powersetCard (k - 1) (univ.erase i)) (fun S => ∑ j ∈ S, x j)
    (powersetCard_nonempty.2 (by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega))
  obtain ⟨A1, A2⟩ := mem_powersetCard.1 hA
  have iA : i ∉ A := fun h => (mem_erase.1 (A1 h)).1 rfl
  refine ⟨i, ?_⟩
  rcases le_or_gt 0 (x i + ∑ j ∈ A, x j) with h0 | h0
  · -- every set through `i` wins
    have sub : KSums.star k i ⊆ wins k x := fun S hS => by
      obtain ⟨a, b⟩ := mem_filter.1 hS
      refine mem_filter.2 ⟨a, ?_⟩
      have := bot (S.erase i) (mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ S), by rw [card_erase_of_mem b, (mem_powersetCard.1 a).2]⟩)
      rw [← add_sum_erase S x b]; linarith
    exact (eq_of_subset_of_card_le sub (by rw [hc, part18.cardStar k n i hk])).symm
  -- otherwise two disjoint sets win, which is one too many
  exfalso
  obtain ⟨U, hU⟩ : ∃ U, U = insert i A := ⟨_, rfl⟩
  have cU : #U = k := by rw [hU, card_insert_of_notMem iA, A2]; omega
  have neg : ∑ j ∈ U, x j < 0 := by rw [hU, sum_insert iA]; exact h0
  have iU : i ∈ U := hU ▸ mem_insert_self _ _
  obtain ⟨apart, sharp⟩ := step_sharp hk (by omega) h.bound x hx hc
  obtain ⟨j, hj, star⟩ := exact_on h (Ω := Uᶜ) (by rw [card_compl, cU, Fintype.card_fin]) x (by have := sum_add_sum_compl U x; linarith) (sharp U cU neg)
  obtain ⟨Z, hZ, cZ⟩ := exists_subset_card_eq (s := Uᶜ.erase j) (n := k - 1) (by rw [card_erase_of_mem hj, card_compl, cU, Fintype.card_fin]; omega)
  obtain ⟨Z', hZ', cZ'⟩ := exists_subset_card_eq (s := (Uᶜ.erase j) \ Z) (n := k - 1) (by
    rw [card_sdiff_of_subset hZ, cZ, card_erase_of_mem hj, card_compl, cU, Fintype.card_fin]; omega)
  have hZ'' := hZ'.trans sdiff_subset
  have out : ∀ Y ⊆ Uᶜ.erase j, j ∉ Y ∧ i ∉ Y ∧ insert j Y ⊆ Uᶜ := fun Y hY =>
    ⟨fun h => (mem_erase.1 (hY h)).1 rfl, fun h => mem_compl.1 (mem_erase.1 (hY h)).2 iU, insert_subset hj (hY.trans (erase_subset _ _))⟩
  obtain ⟨o1, o2, o3⟩ := out Z hZ
  obtain ⟨q1, q2, q3⟩ := out Z' hZ''
  have w1 := (star (insert j Z) o3 (by rw [card_insert_of_notMem o1, cZ]; omega)).2 (mem_insert_self _ _)
  have w2 := (star (insert j Z') q3 (by rw [card_insert_of_notMem q1, cZ']; omega)).2 (mem_insert_self _ _)
  have w3 : 0 ≤ ∑ a ∈ insert i Z', x a := by
    rw [sum_insert q1] at w2; rw [sum_insert q2]; linarith [top j (mem_univ j)]
  refine apart (insert j Z) (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem o1, cZ]; omega⟩, w1⟩) (insert i Z')
    (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem q2, cZ']; omega⟩, w3⟩) (disjoint_left.2 fun a ha hb => ?_)
  rcases mem_insert.1 ha with rfl | ha
  · rcases mem_insert.1 hb with rfl | hb
    · exact mem_compl.1 hj iU
    · exact q1 hb
  · rcases mem_insert.1 hb with rfl | hb
    · exact o2 ha
    · exact (mem_sdiff.1 (hZ' hb)).2 ha

/-! ### All `n ≥ 4 k` -/

/-- **The star bound for all large `k` and all `n ≥ 4 k`**, with equality only for full stars, from the published theorem for `3 k < n < 4 k`. -/
theorem star_large (hA : ExactMinimum (1 / 3)) : StarLarge := by
  obtain ⟨K₁, H1⟩ := star_near
  obtain ⟨K₂, H2⟩ := star_below hA
  refine ⟨K₁ + K₂ + 1, fun k hk n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge (25 * k) (6 * n) with h | h
    · refine exact_step (by omega) (by omega) ?_
      rcases Nat.lt_or_ge (n - k) (4 * k) with h' | h'
      · exact H2 k (by omega) (n - k) (by omega) h'
      · exact ih (n - k) (by omega) h'
    · exact H1 k (by omega) n hn h

end AK
