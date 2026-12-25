import AK.Kinds
import KSums.Part18

/-!
# `n = 3 k`, for every `k`

One of three disjoint `k`-sets has nonnegative sum, so at least a third of all `k`-sets have. If it is exactly a third, two disjoint `k`-sets never
both win. Let `x i` be the largest number and `A` the `k - 1` others with least sum. If `{i} ∪ A` wins, then so does every `k`-set through `i`. If it
loses, then of two complementary `k`-sets in the rest exactly one wins, and an exchange of a point of a winning set keeps it winning: so all win.
-/

namespace AK

open Finset hiding dens
open Real KSums

/-- Three blocks: at least a third of the `k`-sets win, and more if two disjoint ones do. -/
lemma third_wins {n k : ℕ} (hn : n = 3 * k) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) :
    n.choose k ≤ 3 * #(wins k x) ∧ ∀ P Q : Finset (Fin n), #P = k → #Q = k → Disjoint P Q → 0 ≤ ∑ i ∈ P, x i → 0 ≤ ∑ i ∈ Q, x i → n.choose k < 3 * #(wins k x) := by
  classical
  let W : Finset (Fin n) → ℝ := chi fun S => 0 ≤ ∑ i ∈ S, x i
  have F0 : (0 : ℝ) < (Fintype.card (Fin n)).factorial := by exact_mod_cast Nat.factorial_pos _
  have C0 : (0 : ℝ) < n.choose k := choose_cast_pos (by omega)
  -- the sum over the images of three blocks
  have key : ∀ P Q : Finset (Fin n), #P = k → #Q = k → Disjoint P Q →
      (∀ σ : Equiv.Perm (Fin n), 1 ≤ W (P.map σ.toEmbedding) + W (Q.map σ.toEmbedding) + W ((P ∪ Q)ᶜ.map σ.toEmbedding)) ∧
      ∑ σ : Equiv.Perm (Fin n), (W (P.map σ.toEmbedding) + W (Q.map σ.toEmbedding) + W ((P ∪ Q)ᶜ.map σ.toEmbedding)) =
        3 * #(wins k x) / n.choose k * (Fintype.card (Fin n)).factorial := fun P Q hP hQ hPQ => by
    have hR : #(P ∪ Q)ᶜ = k := by rw [card_compl, card_union_of_disjoint hPQ, hP, hQ, Fintype.card_fin]; omega
    constructor
    · intro σ
      have s : ∑ i ∈ P.map σ.toEmbedding, x i + ∑ i ∈ Q.map σ.toEmbedding, x i + ∑ i ∈ (P ∪ Q)ᶜ.map σ.toEmbedding, x i = ∑ i, x i := by
        rw [sum_map, sum_map, sum_map, ← sum_union hPQ, sum_add_sum_compl]; exact Equiv.sum_comp σ x
      have p : ∀ S, 0 ≤ W S := fun S => chi_nonneg _ _
      have o : ∀ S : Finset (Fin n), 0 ≤ ∑ i ∈ S, x i → W S = 1 := fun S h => by simp [W, chi, h]
      by_cases a : 0 ≤ ∑ i ∈ P.map σ.toEmbedding, x i
      · linarith [o _ a, p (Q.map σ.toEmbedding), p ((P ∪ Q)ᶜ.map σ.toEmbedding)]
      by_cases b : 0 ≤ ∑ i ∈ Q.map σ.toEmbedding, x i
      · linarith [o _ b, p (P.map σ.toEmbedding), p ((P ∪ Q)ᶜ.map σ.toEmbedding)]
      · linarith [o ((P ∪ Q)ᶜ.map σ.toEmbedding) (by linarith), p (P.map σ.toEmbedding), p (Q.map σ.toEmbedding)]
    · have e : ∀ S : Finset (Fin n), #S = k → ∑ σ : Equiv.Perm (Fin n), W (S.map σ.toEmbedding) = #(wins k x) / n.choose k * (Fintype.card (Fin n)).factorial := fun S hS => by
        have m := perm_mean S W
        rw [div_eq_iff F0.ne', hS] at m
        rw [m, lmean, card_univ, Fintype.card_fin, card_wins]
      rw [sum_add_distrib, sum_add_distrib, e P hP, e Q hQ, e _ hR]; ring
  have cp : ∑ _σ : Equiv.Perm (Fin n), (1 : ℝ) = (Fintype.card (Fin n)).factorial := by simp [Fintype.card_perm]
  constructor
  · obtain ⟨P, -, hP⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simp; omega)
    obtain ⟨Q, hQP, hQ⟩ := exists_subset_card_eq (s := Pᶜ) (n := k) (by rw [card_compl, hP, Fintype.card_fin]; omega)
    obtain ⟨k1, k2⟩ := key P Q hP hQ (disjoint_left.2 fun a ha hb => (mem_compl.1 (hQP hb)) ha)
    have := sum_le_sum fun σ (_ : σ ∈ univ) => k1 σ
    rw [k2, cp] at this
    have := le_of_mul_le_mul_right (by linarith : 1 * ((Fintype.card (Fin n)).factorial : ℝ) ≤ _) F0
    rw [one_le_div C0] at this
    exact_mod_cast this
  · intro P Q hP hQ hPQ wP wQ
    obtain ⟨k1, k2⟩ := key P Q hP hQ hPQ
    have := sum_lt_sum (fun σ (_ : σ ∈ univ) => k1 σ) ⟨1, mem_univ _, by
      have m : ∀ S : Finset (Fin n), S.map (1 : Equiv.Perm (Fin n)).toEmbedding = S := fun S => by ext a; rw [mem_map_equiv]; rfl
      rw [m, m, m]
      have a : W P = 1 := by simp [W, chi, wP]
      have b : W Q = 1 := by simp [W, chi, wQ]
      have c : 0 ≤ W (P ∪ Q)ᶜ := chi_nonneg _ _
      linarith⟩
    rw [k2, cp] at this
    have := lt_of_mul_lt_mul_right (by linarith : 1 * ((Fintype.card (Fin n)).factorial : ℝ) < _) F0.le
    rw [one_lt_div C0] at this
    exact_mod_cast this

/-- If disjoint `k`-sets never both win, the family of the `k`-sets through a largest number wins. -/
lemma star_wins {n k : ℕ} (hk : 1 ≤ k) (hn : n = 3 * k) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i)
    (hd : ∀ P Q : Finset (Fin n), #P = k → #Q = k → Disjoint P Q → 0 ≤ ∑ i ∈ P, x i → ¬0 ≤ ∑ i ∈ Q, x i) :
    ∃ i, ∀ S : Finset (Fin n), #S = k → i ∈ S → 0 ≤ ∑ j ∈ S, x j := by
  classical
  obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin n)) x ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨i, ?_⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image (powersetCard (k - 1) (univ.erase i)) (fun A => ∑ j ∈ A, x j)
    (powersetCard_nonempty.2 (by rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega))
  obtain ⟨hA1, hA2⟩ := mem_powersetCard.1 hA
  have iA : i ∉ A := fun h => by simpa using hA1 h
  by_cases hL : 0 ≤ ∑ j ∈ insert i A, x j
  · intro S hS hiS
    have := hmin (S.erase i) (mem_powersetCard.2 ⟨erase_subset_erase i (subset_univ S), by rw [card_erase_of_mem hiS, hS]⟩)
    rw [sum_insert iA] at hL
    rw [← add_sum_erase S x hiS]; linarith
  exfalso
  set R := (insert i A)ᶜ with hR
  have cL : #(insert i A) = k := by rw [card_insert_of_notMem iA, hA2]; omega
  have cR : #R = 2 * k := by rw [hR, card_compl, cL, Fintype.card_fin]; omega
  have iR : i ∉ R := by simp [hR]
  -- of two complementary sets in `R` one wins
  have one : ∀ P ⊆ R, 0 ≤ ∑ j ∈ P, x j ∨ 0 ≤ ∑ j ∈ R \ P, x j := fun P hP => by
    have a := sum_sdiff hP (f := x)
    have b := sum_add_sum_compl (insert i A) x
    by_contra hc; push Not at hc hL
    linarith [hc.1, hc.2]
  -- exchanges
  have swap : ∀ P ⊆ R, #P = k → 0 ≤ ∑ j ∈ P, x j → ∀ p ∈ P, ∀ q ∈ R \ P, 0 ≤ ∑ j ∈ insert q (P.erase p), x j := fun P hP cP wP p hp q hq => by
    obtain ⟨q1, q2⟩ := mem_sdiff.1 hq
    have iP : i ∉ P := fun h => iR (hP h)
    have w1 : 0 ≤ ∑ j ∈ insert i (P.erase p), x j := by
      rw [sum_insert (by simp [iP])]; rw [← add_sum_erase P x hp] at wP; linarith [hi p (mem_univ p)]
    have cQ : #(insert p ((R \ P).erase q)) = k := by
      rw [card_insert_of_notMem (by simp [hp]), card_erase_of_mem hq, card_sdiff_of_subset hP, cR, cP]; omega
    have l := hd (insert i (P.erase p)) (insert p ((R \ P).erase q)) (by rw [card_insert_of_notMem (by simp [iP]), card_erase_of_mem hp, cP]; omega) cQ
      (disjoint_left.2 fun a ha hb => by
        simp only [mem_insert, mem_erase, mem_sdiff] at ha hb
        rcases ha with rfl | ha
        · rcases hb with rfl | hb
          · exact iP hp
          · exact iR hb.2.1
        · rcases hb with rfl | hb
          · exact ha.1 rfl
          · exact hb.2.2 ha.2) w1
    have sub : insert q (P.erase p) ⊆ R := insert_subset q1 ((erase_subset p P).trans hP)
    have e : R \ insert q (P.erase p) = insert p ((R \ P).erase q) := by
      ext a; simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases h : a = p
        · exact Or.inl h
        · exact Or.inr ⟨h2, h1, fun h' => h (by by_contra hne; exact absurd (h3 hne) (by simpa using h'))⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hP hp, fun h => q2 (h ▸ hp), fun h => absurd rfl h⟩
        · exact ⟨h2, h1, fun _ => h3⟩
    rcases one _ sub with h | h
    · exact h
    · rw [e] at h; exact absurd h l
  -- all `k`-sets in `R` win
  obtain ⟨P, hP, cP, wP⟩ : ∃ P ⊆ R, #P = k ∧ 0 ≤ ∑ j ∈ P, x j := by
    obtain ⟨P, hP, cP⟩ := exists_subset_card_eq (s := R) (n := k) (by omega)
    rcases one P hP with h | h
    · exact ⟨P, hP, cP, h⟩
    · exact ⟨R \ P, sdiff_subset, by rw [card_sdiff_of_subset hP]; omega, h⟩
  have all : ∀ (m : ℕ) (T : Finset (Fin n)), T ⊆ R → #T = k → #(T \ P) = m → 0 ≤ ∑ j ∈ T, x j := by
    intro m
    induction m with
    | zero =>
      intro T _ cT h
      have : T ⊆ P := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h)
      rw [eq_of_subset_of_card_le this (by omega)]; exact wP
    | succ m ih =>
      intro T hT cT h
      obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < #(T \ P))
      obtain ⟨t1, t2⟩ := mem_sdiff.1 ht
      obtain ⟨p, hp⟩ : (P \ T).Nonempty := by
        rw [sdiff_nonempty]; intro h'
        have := eq_of_subset_of_card_le h' (by omega); rw [this] at t2; exact t2 t1
      obtain ⟨p1, p2⟩ := mem_sdiff.1 hp
      have pt : p ≠ t := fun h => p2 (h ▸ t1)
      have w := ih (insert p (T.erase t)) (insert_subset (hP p1) ((erase_subset t T).trans hT))
        (by rw [card_insert_of_notMem (by simp [p2]), card_erase_of_mem t1, cT]; omega) (by
          have : insert p (T.erase t) \ P = (T \ P).erase t := by
            ext a; simp only [mem_sdiff, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | h1, h2⟩
              · exact absurd p1 h2
              · exact ⟨h1.1, h1.2, h2⟩
            · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
          rw [this, card_erase_of_mem ht, h]; omega)
      have w2 := swap _ (insert_subset (hP p1) ((erase_subset t T).trans hT)) (by rw [card_insert_of_notMem (by simp [p2]), card_erase_of_mem t1, cT]; omega)
        w p (mem_insert_self _ _) t (mem_sdiff.2 ⟨hT t1, by simp [pt.symm]⟩)
      rwa [erase_insert (by simp [p2]), insert_erase t1] at w2
  have dj : Disjoint P (R \ P) := disjoint_sdiff
  exact hd P (R \ P) cP (by rw [card_sdiff_of_subset hP]; omega) dj wP (all _ (R \ P) sdiff_subset (by rw [card_sdiff_of_subset hP]; omega) rfl)

/-- **The exact minimum for `n = 3 k`**, for every `k ≥ 1`: only the stars attain it. -/
theorem exact_three {n k : ℕ} (hk : 1 ≤ k) (hn : n = 3 * k) : ExactAt n k := by
  have h3 : 3 * cS n k = n.choose k := by
    have e := star_frac (n := n) hk (by omega)
    have : (3 * (n - 1).choose (k - 1) : ℝ) = n.choose k := by
      have k0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [e, hn]; push_cast; field_simp
    unfold cS; exact_mod_cast this
  have hl : least n k = cS n k := by unfold least; simp [hn]
  have ha : admitted n k = {kS} := by unfold admitted; simp [hn]
  rw [ExactAt, hl]
  refine ⟨fun x hx => ?_, fun x hx he => ?_, fun τ hτ J hJ => ?_, kS, by simp [ha], fun J hJ => card_S hk hJ⟩
  · have := (third_wins hn x hx).1; omega
  · obtain ⟨-, h⟩ := third_wins hn x hx
    obtain ⟨i, hi⟩ := star_wins hk hn x hx fun P Q hP hQ hPQ wP wQ => by have := h P Q hP hQ hPQ wP wQ; omega
    refine ⟨kS, by simp [ha], {i}, by simp [kS], ?_⟩
    refine (eq_of_subset_of_card_le (fun S hS => ?_) (by rw [he, card_S hk (by simp [kS])])).symm
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨h1, hi S (mem_powersetCard.1 h1).2 ?_⟩
    by_contra hc
    rw [inter_singleton_of_notMem hc] at h2; simp [kS] at h2
  · obtain ⟨x, s, w⟩ := occurs hk (by omega) hτ hJ
    exact ⟨x, s.ge, w⟩

end AK
