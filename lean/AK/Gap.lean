import AK.Zone

/-!
# From the zones to the gap for bits

`Closed → BitGap`: a list whose probability is close to `low p` lies in a zone, by `Closed`; then the error of the zone is small
(`InZone.gap`), uniformly in the bias and the list; and the lists become sets of indices (`bad_eq`).
-/

namespace AK

open Finset Real KSums

variable {p κ : ℝ} {τ : Kind}

lemma prob_T (p : ℝ) : kT.prob p = 3 * p ^ 2 * (1 - p) + p ^ 3 := by simp [Kind.prob, kT, Nat.choose]
lemma prob_M (p : ℝ) : kM.prob p = (1 - p) ^ 5 + 5 * p * (1 - p) ^ 4 := by simp [Kind.prob, kM, Nat.choose]
lemma prob_P (p : ℝ) : kP.prob p = 10 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5 := by simp [Kind.prob, kP, Nat.choose]; ring
lemma prob_Z (p : ℝ) : kZ.prob p = (1 - p) ^ 2 := by simp [Kind.prob, kZ]

/-- An admitted family has probability at least `low p`. -/
lemma low_le_prob (h1 : 1 / 3 < p) (h2 : p < 1 / 2) (h : τ ∈ admittedAt p) : low p ≤ τ.prob p := by
  unfold admittedAt at h; unfold low
  have zt : p ≤ 2 / 5 → kT.prob p ≤ kZ.prob p := fun h => by rw [prob_T, prob_Z]; nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg p)]
  split_ifs at h ⊢ with c1 c2 <;> simp only [mem_insert, mem_singleton] at h
  · rcases h with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (zt c1.le)
  · rcases h with rfl | rfl
    · exact le_rfl
    · exact zt c2.le
  · rcases h with rfl | rfl | rfl
    · refine (min_le_left _ _).trans ?_
      rw [prob_T, prob_P]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg p) (sq_nonneg (1 - p))) (by linarith : 0 ≤ 1 - 2 * p)]
    · exact min_le_left _ _
    · exact min_le_right _ _

lemma admitted_j (h : τ ∈ admittedAt p) : τ.j ≤ 5 := by
  unfold admittedAt at h
  split_ifs at h <;> simp only [mem_insert, mem_singleton] at h <;> rcases h with rfl | rfl | rfl <;> decide

/-- The probability that the event and the family disagree, over the patterns of the head. -/
noncomputable def bad (p : ℝ) (τ : Kind) (a : Fin τ.j → ℝ) (r : List ℝ) : ℝ :=
  ∑ A : Finset (Fin τ.j), pw p A * if #A ∈ τ.R then 1 - pr p r (off p a A) else pr p r (off p a A)

lemma bad_eq (p : ℝ) (τ : Kind) (a : Fin τ.j → ℝ) (r : List ℝ) :
    bad p τ a r = pr p (List.ofFn a ++ r) 0 - τ.prob p + 2 * ∑ A : Finset (Fin τ.j) with #A ∈ τ.R, pw p A * (1 - pr p r (off p a A)) := by
  rw [pr_head, prob_eq, bad, mul_sum, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun A _ => by split_ifs <;> ring

/-- **The gap in a zone**: near the least probability the error is small, uniformly. -/
theorem InZone.gap {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) : ∃ η > 0, ∀ p : ℝ, 1 / 3 < p → p < 1 / 2 → ∀ (τ : Kind) (l : List ℝ), τ.j ≤ 5 → InZone p κ τ l →
    pr p l 0 < τ.prob p + η → ∃ (a : Fin τ.j → ℝ) (r : List ℝ), l.Perm (List.ofFn a ++ r) ∧ bad p τ a r ≤ δ := by
  set e := min (κ / 8) (δ / 4 * κ ^ 2 / 8) with he
  have e0 : 0 < e := lt_min (by positivity) (by positivity)
  refine ⟨min (δ / 2) ((1 / 3) ^ 5 * e), lt_min (by positivity) (by positivity), fun p h1 h2 τ l hj h hp' => ?_⟩
  obtain ⟨a, r, H, θ, lam, s, G, hp, H0, hr, hG, hGR, hθ, hl, ok⟩ := h
  refine ⟨a, r, hp, ?_⟩
  have h0 : 0 < p := by linarith
  have w0 : 0 ≤ τ.prob p := prob_nonneg h0.le (by linarith)
  have w1 : τ.prob p ≤ 1 := prob_le_one h0.le (by linarith)
  have g0 := patP_pos h0 (by linarith : p < 1) hG
  have g1 : (1 / 3) ^ 5 ≤ patP p G := by
    obtain ⟨A, hA⟩ := hG
    refine le_trans ?_ (single_le_sum (f := fun A : Finset (Fin τ.j) => pw p A) (fun A _ => pw_nonneg h0.le (by linarith) A) hA)
    have c : #A ≤ τ.j := by simpa using card_le_univ A
    calc ((1 : ℝ) / 3) ^ 5 ≤ (1 / 3) ^ τ.j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = (1 / 3) ^ #A * (1 / 3) ^ (τ.j - #A) := by rw [← pow_add]; congr 1; omega
      _ ≤ p ^ #A * (1 - p) ^ (τ.j - #A) := by gcongr; linarith
  have ρ0 : 0 ≤ τ.prob p / patP p G := div_nonneg w0 g0.le
  obtain ⟨u, V, eu, eV, u0, u1, V0, V1, hu, hZ⟩ := zone_facts h1 h2 H0 hr ok
  have t := zone_total h0.le (by linarith) hGR hθ hl (r := r)
  rw [← pr_perm p hp, ← eV, show pr p r (θ * H) = 1 - u by rw [eu]; ring] at t
  set ρ := τ.prob p / patP p G
  have ew : τ.prob p = ρ * patP p G := by simp only [ρ]; field_simp
  have hη1 := min_le_left (δ / 2) ((1 / 3) ^ 5 * e)
  have hη2 := min_le_right (δ / 2) ((1 / 3) ^ 5 * e)
  -- `u` is small
  have us : u ≤ δ / 4 := by
    by_contra hc
    push Not at hc
    have up : 0 < u := lt_trans (by positivity) hc
    have hV : V ≤ ρ * u + e := by
      refine le_of_mul_le_mul_left ?_ g0
      have k := mul_le_mul_of_nonneg_right g1 e0.le
      rw [show patP p G * (ρ * u + e) = τ.prob p * u + patP p G * e by rw [ew]; ring]; linarith
    have b := bb_facts h0.le h2.le
    have C0 : 0 ≤ cC p := by have := mul_nonneg b.2.1 (sub_nonneg.2 b.2.2); unfold cC; linarith
    have C2 : cC p ≤ 2 := by unfold cC; nlinarith [b.2.1, b.2.2]
    have D0 : 0 ≤ cD p := div_nonneg (mul_nonneg b.2.1 (by linarith [b.2.1])) (by norm_num)
    have D1 : cD p ≤ 1 := by unfold cD; nlinarith [b.2.1, b.2.2]
    have k1 : √(V / u) ≤ √ρ + κ / 2 := by
      have : V / u ≤ ρ + (κ / 2) ^ 2 := by
        rw [div_le_iff₀ up]
        have a1 : e ≤ δ / 4 * κ ^ 2 / 8 := min_le_right _ _
        have a2 : δ / 4 * κ ^ 2 ≤ u * κ ^ 2 := by gcongr
        have a3 : 0 ≤ u * κ ^ 2 := by positivity
        nlinarith
      refine (sqrt_le_sqrt this).trans ((sqrt_le_iff).2 ⟨by positivity, ?_⟩)
      nlinarith [sq_sqrt ρ0, mul_nonneg (sqrt_nonneg ρ) hκ.le]
    have k2 := mul_le_mul_of_nonneg_left hu ρ0
    have k3 := mul_le_mul_of_nonneg_left (hV.trans (add_le_add_left k2 e)) C0
    have k4 := mul_le_mul_of_nonneg_left k1 D0
    have a1 : e ≤ κ / 8 := min_le_left _ _
    have k5 : cC p * e ≤ 2 * (κ / 8) := mul_le_mul C2 a1 e0.le (by norm_num)
    have k6 : cD p * (κ / 2) ≤ 1 * (κ / 2) := by gcongr
    rw [mul_add] at k3 k4
    linarith [hZ up]
  rw [bad_eq, ← pr_perm p hp]
  have k : ∑ A : Finset (Fin τ.j) with #A ∈ τ.R, pw p A * (1 - pr p r (off p a A)) ≤ τ.prob p * u := by
    rw [prob_eq, sum_mul]
    refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (pw_nonneg h0.le (by linarith) A)
    have := pr_mono h0.le (by linarith : p ≤ 1) r (hθ A (mem_filter.1 hA).2)
    linarith
  nlinarith [mul_le_mul w1 us u0 zero_le_one]

/-! ### Lists and indices -/

lemma perm_map_inv {α : Type*} {y : α → ℝ} : ∀ (l' : List ℝ) (L : List α), (L.map y).Perm l' → ∃ L', L.Perm L' ∧ L'.map y = l' := by
  classical
  intro l'
  induction l' with
  | nil => intro L h; exact ⟨[], by simpa using h, rfl⟩
  | cons w r ih =>
    intro L h
    obtain ⟨i, L', hL, hi, hr⟩ := perm_map_cons h
    obtain ⟨L'', h1, h2⟩ := ih L' hr
    exact ⟨i :: L'', hL.trans (h1.cons i), by rw [List.map_cons, hi, h2]⟩

/-- A list and its head as a set of indices. -/
lemma indices {n j : ℕ} {y : Fin n → ℝ} {a : Fin j → ℝ} {r : List ℝ} (h : (List.ofFn y).Perm (List.ofFn a ++ r)) :
    ∃ (e : Fin j ↪ Fin n) (L : List (Fin n)), (∀ i, y (e i) = a i) ∧ L.Nodup ∧ L.toFinset = (univ.map e)ᶜ ∧ L.map y = r := by
  rw [List.ofFn_eq_map] at h
  obtain ⟨L, hL, hm⟩ := perm_map_inv _ _ h
  obtain ⟨L1, L2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hm
  have hl : L1.length = j := by have := congrArg List.length h1; simpa using this
  have nd : (L1 ++ L2).Nodup := hL.nodup_iff.1 (List.nodup_finRange n)
  obtain ⟨n1, n2, dis⟩ := List.nodup_append.1 nd
  let e : Fin j ↪ Fin n := ⟨fun i => L1.get (i.cast hl.symm), fun i i' hi => by
    have := (List.Nodup.get_inj_iff n1).1 hi; exact Fin.cast_injective _ this⟩
  have he : ∀ x, x ∈ univ.map e ↔ x ∈ L1 := fun x => by
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact List.get_mem _ _
    · intro hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
      exact ⟨i.cast hl, by simpa [e] using hi⟩
  refine ⟨e, L2, fun i => ?_, n2, ?_, h2⟩
  · have := List.getElem_of_eq h1 (i := i) (by simp [hl])
    simpa [e] using this
  · ext x
    have hx := hL.mem_iff (a := x)
    simp only [List.mem_finRange, true_iff, List.mem_append] at hx
    rw [List.mem_toFinset, mem_compl, he]
    exact ⟨fun h h' => dis x h' x h rfl, fun h => hx.resolve_left h⟩

/-- The trials outside and inside a set of indices. -/
lemma sum_split {n j : ℕ} (p : ℝ) (e : Fin j ↪ Fin n) (F : Finset (Fin n) → ℝ) : ∑ B : Finset (Fin n), p ^ #B * (1 - p) ^ (n - #B) * F B =
    ∑ A : Finset (Fin j), pw p A * ∑ C ∈ (univ.map e)ᶜ.powerset, p ^ #C * (1 - p) ^ (#(univ.map e)ᶜ - #C) * F (A.map e ∪ C) := by
  simp only [mul_sum]
  rw [← sum_product']
  have cj : #(univ.map e) = j := by simp
  have cc := card_add_card_compl (univ.map e)
  rw [cj, Fintype.card_fin] at cc
  symm
  refine sum_bij' (fun x _ => x.1.map e ∪ x.2) (fun B _ => (univ.filter fun i => e i ∈ B, B ∩ (univ.map e)ᶜ)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_univ _
  · intro B _; simp
  · rintro ⟨A, C⟩ hx
    simp only [mem_product, mem_univ, true_and, mem_powerset] at hx
    have hd : ∀ i, e i ∉ C := fun i hi => (mem_compl.1 (hx hi)) (mem_map_of_mem e (mem_univ i))
    refine Prod.ext ?_ ?_
    · ext i; simp [hd]
    · ext x; simp only [mem_inter, mem_union, mem_compl, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, _, rfl⟩ | h, h'⟩
        · exact absurd ⟨i, rfl⟩ h'
        · exact h
      · intro h; exact ⟨Or.inr h, fun ⟨i, hi⟩ => hd i (hi ▸ h)⟩
  · intro B _
    ext x; simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, mem_inter, mem_compl]
    constructor
    · rintro (⟨i, hi, rfl⟩ | h)
      · exact hi
      · exact h.1
    · intro h
      by_cases hx : ∃ i, e i = x
      · obtain ⟨i, rfl⟩ := hx; exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨h, hx⟩
  · rintro ⟨A, C⟩ hx
    simp only [mem_product, mem_univ, true_and, mem_powerset] at hx
    have hd : Disjoint (A.map e) C := disjoint_left.2 fun y hy hy' => by
      obtain ⟨i, _, rfl⟩ := mem_map.1 hy
      exact (mem_compl.1 (hx hy')) (mem_map_of_mem e (mem_univ i))
    have c1 := card_le_card hx
    have c2 : #A ≤ j := by simpa using card_le_univ A
    rw [card_union_of_disjoint hd, card_map, pw, show n - (#A + #C) = (j - #A) + (#(univ.map e)ᶜ - #C) by omega, pow_add, pow_add]; ring

/-- The probability of disagreement, for sets of indices. -/
lemma prodP_bad {n : ℕ} (p : ℝ) (τ : Kind) {y : Fin n → ℝ} {a : Fin τ.j → ℝ} {r : List ℝ} (h : (List.ofFn y).Perm (List.ofFn a ++ r)) :
    ∃ J : Finset (Fin n), #J = τ.j ∧ prodP p (fun B => ¬(Half p y B ↔ #(B ∩ J) ∈ τ.R)) = bad p τ a r := by
  classical
  obtain ⟨e, L, ha, nd, hL, hr⟩ := indices h
  refine ⟨univ.map e, by simp, ?_⟩
  have e1 := sum_split p e fun B => if ¬(Half p y B ↔ #(B ∩ univ.map e) ∈ τ.R) then 1 else 0
  have e2 : prodP p (fun B => ¬(Half p y B ↔ #(B ∩ univ.map e) ∈ τ.R)) =
      ∑ B : Finset (Fin n), p ^ #B * (1 - p) ^ (n - #B) * if ¬(Half p y B ↔ #(B ∩ univ.map e) ∈ τ.R) then 1 else 0 := by
    unfold prodP; rw [Fintype.card_fin]; exact sum_congr rfl fun B _ => by split_ifs <;> simp
  rw [e2, e1]
  refine sum_congr rfl fun A _ => ?_
  congr 1
  have hc : ∀ C ⊆ (univ.map e)ᶜ, #((A.map e ∪ C) ∩ univ.map e) = #A ∧ (Half p y (A.map e ∪ C) ↔ 0 ≤ off p a A + (∑ i ∈ C, y i - p * ∑ i ∈ (univ.map e)ᶜ, y i)) := fun C hC => by
    have hd : Disjoint C (univ.map e) := disjoint_left.2 fun x hx => mem_compl.1 (hC hx)
    have hd' : Disjoint (A.map e) C := (disjoint_of_subset_right (map_subset_map.2 (subset_univ A)) hd).symm
    constructor
    · rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hd, union_empty, inter_eq_left.2 (map_subset_map.2 (subset_univ A)), card_map]
    · unfold Half off
      rw [sum_union hd', sum_map, ← sum_add_sum_compl (univ.map e) y, sum_map]
      simp only [ha]
      exact iff_of_eq (congrArg _ (by ring))
  have s : ∀ f : ℝ → ℝ, ∑ C ∈ (univ.map e)ᶜ.powerset, p ^ #C * (1 - p) ^ (#(univ.map e)ᶜ - #C) * f (off p a A + (∑ i ∈ C, y i - p * ∑ i ∈ (univ.map e)ᶜ, y i)) =
      ex p f r (off p a A) := fun f => by rw [← hL, sum_powerset_ex p y f L nd, hr]
  by_cases hA : #A ∈ τ.R
  · rw [ite_eq_left hA, ← ex_neg, ← s]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨c1, c2⟩ := hc C (mem_powerset.1 hC)
    rw [c1]; simp only [hA, iff_true, c2]; split_ifs <;> simp_all
  · rw [ite_eq_right hA, pr, ← s]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨c1, c2⟩ := hc C (mem_powerset.1 hC)
    rw [c1]; simp only [hA, iff_false, not_not, c2]

/-- **The computation gives the gap for bits.** -/
theorem bitGap_of_closed (h : Closed) : BitGap := by
  obtain ⟨κ, hκ, H⟩ := h
  intro δ hδ
  obtain ⟨η, hη, G⟩ := InZone.gap hκ hδ
  refine ⟨min κ η, lt_min hκ hη, fun p h1 h2 m a hp => ?_⟩
  rw [part10.total] at hp
  rcases H p h1 h2 (List.ofFn a) with c | ⟨τ, hτ, hz⟩
  · linarith [min_le_left κ η]
  obtain ⟨b, r, hb, hbad⟩ := G p h1 h2 τ _ (admitted_j hτ) hz (by linarith [min_le_right κ η, low_le_prob h1 h2 hτ])
  obtain ⟨J, hJ, e⟩ := prodP_bad p τ hb
  exact ⟨τ, hτ, J, hJ, e.trans_le hbad⟩

end AK
