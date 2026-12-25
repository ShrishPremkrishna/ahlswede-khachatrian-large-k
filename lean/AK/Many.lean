import KSums.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# The star bound for large `n`

Two facts, both for every `k`.

* **One step up** (N. Manickam and D. Miklós, 1988): if the star bound holds for `n - k` numbers, then it holds for `n` (`star_step`). If a `k`-set
  loses, the other `n - k` numbers have positive total, so many `k`-sets disjoint from it win; count the pairs.
* **For `n` large against `k`** the star bound holds (`star_many`). First proved by Bier and Manickam (1987) and by Manickam and Miklós (1988). This is the proof of P. Frankl
  (On the number of nonnegative sums, J. Combin. Theory Ser. B 103 (2013), 647-649, for `n ≥ (3/2) k ^ 3`) with another last step. Take the largest number `x i` and the `k - 1` others with
  least sum. If these `k` numbers have nonnegative total, every `k`-set through `i` wins. If not, remove them: the rest has positive total. Repeat. If this stops after `m ≥ 1`
  removals, all `k`-sets with exactly one of `m + 1` large numbers and `k - 1` of the rest win. If it goes on for `2 k` steps, there are `2 k` numbers, all at least as large as those of
  the rest, `c` the least of them, and a sum of `k - 1` of the rest is at least `- c` with probability at least `1 / k`, since its mean is nonnegative and it is at most
  `(k - 1) c`. (Frankl has two winning blocks in every partition of the rest instead.) In both cases these are at least `(n - 1).choose (k - 1)` sets once `n` is large.
-/

namespace AK

open Finset KSums

/-! ### One step up -/

/-- The star bound for the numbers on a subset of the indices. -/
lemma star_on {n m k : ℕ} (h : StarBound m k) {Ω : Finset (Fin n)} (hΩ : #Ω = m) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i ∈ Ω, x i) :
    (m - 1).choose (k - 1) ≤ #((powersetCard k Ω).filter fun S => 0 ≤ ∑ i ∈ S, x i) := by
  have hm : univ.map (Ω.orderEmbOfFin hΩ).toEmbedding = Ω := by simp
  refine (h (fun i => x (Ω.orderEmbOfFin hΩ i)) ?_).trans ?_
  · rw [← hm, sum_map] at hx; exact hx
  · refine card_le_card_of_injOn (fun S => S.map (Ω.orderEmbOfFin hΩ).toEmbedding) (fun S hS => ?_) fun S _ T _ e => map_injective _ e
    obtain ⟨a, b⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, by rw [card_map]; exact (mem_powersetCard.1 a).2⟩, by rw [sum_map]; exact b⟩
    nth_rw 2 [← hm]; exact map_subset_map.2 (subset_univ S)

/-- **One step up.** -/
theorem star_step {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h : StarBound (n - k) k) : StarBound n k := by
  classical
  intro x hx
  set W := wins k x with hW
  set P := powersetCard k (univ : Finset (Fin n)) with hP
  have sub : W ⊆ P := filter_subset _ _
  have cP : #P = n.choose k := by rw [hP, card_powersetCard, card_univ, Fintype.card_fin]
  -- pairs of a losing set and a winning set, disjoint
  have lo : ∀ U ∈ P \ W, (n - k - 1).choose (k - 1) ≤ #(W.filter fun V => Disjoint U V) := fun U hU => by
    obtain ⟨a, b⟩ := mem_sdiff.1 hU
    have cU := (mem_powersetCard.1 a).2
    have neg : ∑ i ∈ U, x i < 0 := by
      by_contra hc; exact b (mem_filter.2 ⟨a, not_lt.1 hc⟩)
    have pos : 0 ≤ ∑ i ∈ Uᶜ, x i := by have := sum_add_sum_compl U x; linarith
    refine (star_on h (by rw [card_compl, cU, Fintype.card_fin]) x pos).trans (card_le_card fun V hV => ?_)
    obtain ⟨c, d⟩ := mem_filter.1 hV
    obtain ⟨c1, c2⟩ := mem_powersetCard.1 c
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, c2⟩, d⟩, disjoint_left.2 fun i hi hi' => (mem_compl.1 (c1 hi')) hi⟩
  have up : ∀ V ∈ W, #((P \ W).filter fun U => Disjoint U V) ≤ (n - k).choose k := fun V hV => by
    have cV := (mem_powersetCard.1 (sub hV)).2
    have : #(powersetCard k Vᶜ) = (n - k).choose k := by rw [card_powersetCard, card_compl, cV, Fintype.card_fin]
    rw [← this]
    refine card_le_card fun U hU => ?_
    obtain ⟨a, b⟩ := mem_filter.1 hU
    exact mem_powersetCard.2 ⟨fun i hi => mem_compl.2 fun hi' => disjoint_left.1 b hi hi', (mem_powersetCard.1 (mem_sdiff.1 a).1).2⟩
  have count : #(P \ W) * (n - k - 1).choose (k - 1) ≤ #W * (n - k).choose k := by
    calc _ ≤ ∑ U ∈ P \ W, #(W.filter fun V => Disjoint U V) := by rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ lo
      _ = ∑ V ∈ W, #((P \ W).filter fun U => Disjoint U V) := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun U V => Disjoint U V)
      _ ≤ _ := by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ up
  have e1 : #(P \ W) + #W = n.choose k := by rw [← cP]; exact card_sdiff_add_card_eq_card sub
  -- the binomials
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + (j + 1) := ⟨n - (j + 1) - 1, by omega⟩
  have b1 := Nat.add_one_mul_choose_eq m j
  have b2 := Nat.add_one_mul_choose_eq (m + 1 + j) j
  have C0 : 0 < m.choose j := Nat.choose_pos (by omega)
  simp only [show m + 1 + (j + 1) - (j + 1) = m + 1 by omega, show m + 1 - 1 = m by omega, show j + 1 - 1 = j by omega,
    show m + 1 + (j + 1) - 1 = m + 1 + j by omega] at count ⊢
  replace e1 : #(P \ W) + #W = (m + 1 + j + 1).choose (j + 1) := e1
  generalize #(P \ W) = l at *
  generalize #W = w at *
  have s1 : l * (j + 1) ≤ w * (m + 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ C0
    calc l * (j + 1) * m.choose j = (l * m.choose j) * (j + 1) := by ring
      _ ≤ w * (m + 1).choose (j + 1) * (j + 1) := Nat.mul_le_mul_right _ count
      _ = w * (m + 1) * m.choose j := by rw [mul_assoc, ← b1]; ring
  have s2 : (m + 1 + j + 1) * (m + 1 + j).choose j ≤ (m + 1 + j + 1) * w := by
    rw [b2, ← e1]; nlinarith
  exact Nat.le_of_mul_le_mul_left s2 (by omega)

/-- So the star bound for `k` consecutive `n`, from `2 k` on, or for one `n` of each class modulo `k`, gives it for all larger `n`. -/
theorem star_up {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) (h : StarBound m k) (t : ℕ) : StarBound (m + t * k) k := by
  induction t with
  | zero => simpa using h
  | succ t ih => exact star_step hk (by nlinarith) (by rwa [show m + (t + 1) * k - k = m + t * k by rw [add_mul, one_mul]; omega])

/-! ### Large `n` -/

lemma choose_add_le (M r : ℕ) (a : ℕ) : (M + a).choose (r + 1) ≤ M.choose (r + 1) + a * (M + a).choose r := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Nat.choose_succ_succ (M + a) r
    have h2 : (M + a).choose r ≤ (M + a + 1).choose r := Nat.choose_le_choose r (by omega)
    rw [show M + (a + 1) = M + a + 1 by ring, h1]
    nlinarith

/-- Leaving out `a` points of many at most halves a binomial. -/
lemma choose_half {M r a : ℕ} (h : 2 * a * r + r ≤ M + a) : (M + a).choose r ≤ 2 * M.choose r := by
  cases r with
  | zero => simp
  | succ r =>
    have h1 := choose_add_le M r a
    have h2 := Nat.choose_succ_right_eq (M + a) r
    have h3 : 2 * a * (M + a).choose r ≤ (M + a).choose (r + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
      rw [Nat.succ_eq_add_one, h2]
      calc 2 * a * (M + a).choose r * (r + 1) = (M + a).choose r * (2 * a * (r + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-- The sets with one point in `M` and the others in a family of subsets of `Ω`. -/
lemma one_and_rest {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → ℝ) {M Ω : Finset (Fin n)} (hd : Disjoint M Ω) (Z : Finset (Finset (Fin n)))
    (hZ : Z ⊆ powersetCard (k - 1) Ω) (h : ∀ i ∈ M, ∀ S ∈ Z, 0 ≤ x i + ∑ j ∈ S, x j) : #M * #Z ≤ #(wins k x) := by
  classical
  have out : ∀ i ∈ M, ∀ S ∈ Z, i ∉ S := fun i hi S hS hc => disjoint_left.1 hd hi ((mem_powersetCard.1 (hZ hS)).1 hc)
  rw [← card_product]
  refine card_le_card_of_injOn (fun q => insert q.1 q.2) (fun q hq => ?_) fun q hq q' hq' e => ?_
  · obtain ⟨a, b⟩ := mem_product.1 hq
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem (out _ a _ b), (mem_powersetCard.1 (hZ b)).2]; omega
    · rw [sum_insert (out _ a _ b)]; exact h _ a _ b
  · obtain ⟨a, b⟩ := mem_product.1 hq
    obtain ⟨a', b'⟩ := mem_product.1 hq'
    have sb := (mem_powersetCard.1 (hZ b)).1
    have sb' := (mem_powersetCard.1 (hZ b')).1
    have e : insert q.1 q.2 = insert q'.1 q'.2 := e
    have e1 : q.1 = q'.1 := by
      have : q.1 ∈ insert q'.1 q'.2 := e ▸ mem_insert_self _ _
      exact (mem_insert.1 this).resolve_right fun hc => disjoint_left.1 hd a (sb' hc)
    refine Prod.ext e1 ?_
    rw [← erase_insert (out _ a _ b), e, e1, erase_insert (out _ a' _ b')]

/-- `m` removals, or the star bound. -/
lemma removals {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k ^ 3 + 3 * k ^ 2 ≤ n) (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) : ∀ m ≤ 2 * k,
    (n - 1).choose (k - 1) ≤ #(wins k x) ∨
    ∃ M Ω : Finset (Fin n), Disjoint M Ω ∧ #M = m ∧ #Ω = n - m * k ∧ 0 ≤ ∑ i ∈ Ω, x i ∧ ∀ i ∈ M, ∀ j ∈ Ω, x j ≤ x i := by
  classical
  intro m
  induction m with
  | zero => exact fun _ => .inr ⟨∅, univ, by simp, rfl, by simp, hx, by simp⟩
  | succ m ih =>
    intro hm
    have size : (m + 1) * k + k ≤ n := by nlinarith [Nat.mul_le_mul_right k hm, Nat.pow_pos (n := 2) hk]
    rcases ih (by omega) with h | ⟨M, Ω, hd, cM, cΩ, sΩ, big⟩
    · exact .inl h
    have mk : (m + 1) * k = m * k + k := by ring
    have ne : Ω.Nonempty := card_pos.1 (by omega)
    obtain ⟨i, hi, top⟩ := exists_max_image Ω x ne
    obtain ⟨B, hB, bot⟩ := exists_min_image (powersetCard (k - 1) (Ω.erase i)) (fun S => ∑ j ∈ S, x j)
      (powersetCard_nonempty.2 (by rw [card_erase_of_mem hi]; omega))
    obtain ⟨B1, B2⟩ := mem_powersetCard.1 hB
    have iB : i ∉ B := fun h => (mem_erase.1 (B1 h)).1 rfl
    have iM : i ∉ M := fun h => disjoint_left.1 hd h hi
    rcases le_or_gt 0 (x i + ∑ j ∈ B, x j) with h | h
    · left
      have c := one_and_rest hk x (M := insert i M) (Ω := Ω.erase i) (disjoint_left.2 fun a ha hb => by
        rcases mem_insert.1 ha with rfl | ha
        · exact (mem_erase.1 hb).1 rfl
        · exact disjoint_left.1 hd ha (mem_erase.1 hb).2) (powersetCard (k - 1) (Ω.erase i)) Subset.rfl fun a ha S hS => by
        have : x i ≤ x a := by
          rcases mem_insert.1 ha with rfl | ha
          · exact le_rfl
          · exact big a ha i hi
        linarith [bot S hS]
      rw [card_insert_of_notMem iM, cM, card_powersetCard, card_erase_of_mem hi, cΩ] at c
      refine le_trans ?_ c
      rcases Nat.eq_zero_or_pos m with rfl | m0
      · simp
      · have q : m * k ≤ 2 * k ^ 2 := by nlinarith [Nat.mul_le_mul_right k (by omega : m ≤ 2 * k)]
        have := choose_half (M := n - m * k - 1) (r := k - 1) (a := m * k) (by
          have : 2 * (m * k) * (k - 1) + (k - 1) ≤ 2 * (2 * k ^ 2) * k + k := by
            have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 q) (Nat.sub_le k 1); omega
          have : k ≤ k ^ 2 := by nlinarith
          have : 2 * (2 * k ^ 2) * k = 4 * k ^ 3 := by ring
          omega)
        rw [show n - m * k - 1 + m * k = n - 1 by omega] at this
        exact this.trans (Nat.mul_le_mul_right _ (by omega))
    · right
      have sub : insert i B ⊆ Ω := insert_subset hi (B1.trans (erase_subset _ _))
      refine ⟨insert i M, Ω \ insert i B, disjoint_left.2 fun a ha hb => ?_, by rw [card_insert_of_notMem iM, cM], ?_, ?_, fun a ha j hj => ?_⟩
      · obtain ⟨b1, b2⟩ := mem_sdiff.1 hb
        rcases mem_insert.1 ha with rfl | ha
        · exact b2 (mem_insert_self _ _)
        · exact disjoint_left.1 hd ha b1
      · rw [card_sdiff_of_subset sub, cΩ, card_insert_of_notMem iB, B2]; omega
      · have := sum_sdiff (f := x) sub
        rw [sum_insert iB] at this; linarith
      · have hj' := (mem_sdiff.1 hj).1
        rcases mem_insert.1 ha with h | ha
        · rw [h]; exact top j hj'
        · exact big a ha j hj'

/-- The mean of the sums over the subsets of one size. -/
lemma sum_subsets {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (r : ℕ) (x : ι → ℝ) :
    ∑ S ∈ powersetCard (r + 1) Ω, ∑ i ∈ S, x i = ((#Ω - 1).choose r : ℝ) * ∑ i ∈ Ω, x i := by
  have e : ∀ S ∈ powersetCard (r + 1) Ω, ∑ i ∈ S, x i = ∑ i ∈ Ω, if i ∈ S then x i else 0 := fun S hS => by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_powersetCard.1 hS).1]
  rw [sum_congr rfl e, sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  have : #(powersetCard r (Ω.erase i)) = (#Ω - 1).choose r := by rw [card_powersetCard, card_erase_of_mem hi]
  rw [← this]
  refine card_bij' (fun S _ => S.erase i) (fun S _ => insert i S) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_) fun S hS => ?_
  · obtain ⟨a, b⟩ := mem_filter.1 hS
    obtain ⟨a1, a2⟩ := mem_powersetCard.1 a
    exact mem_powersetCard.2 ⟨erase_subset_erase _ a1, by rw [card_erase_of_mem b, a2]; rfl⟩
  · obtain ⟨a1, a2⟩ := mem_powersetCard.1 hS
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨insert_subset hi (a1.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem fun h => (mem_erase.1 (a1 h)).1 rfl, a2]⟩, mem_insert_self _ _⟩
  · exact insert_erase (mem_filter.1 hS).2
  · exact erase_insert fun h => (mem_erase.1 ((mem_powersetCard.1 hS).1 h)).1 rfl

/-- **The star bound for all `n ≥ 4 k ^ 3 + 3 k ^ 2`.** -/
theorem star_many {n k : ℕ} (hk : 1 ≤ k) (hn : 4 * k ^ 3 + 3 * k ^ 2 ≤ n) : StarBound n k := by
  classical
  intro x hx
  rcases removals hk hn x hx (2 * k) le_rfl with h | ⟨M, Ω, hd, cM, cΩ, sΩ, big⟩
  · exact h
  have size : 2 * k * k + k ≤ n := by nlinarith [Nat.pow_pos (n := 2) hk]
  have ne : M.Nonempty := card_pos.1 (by omega)
  obtain ⟨c, hc, least⟩ := exists_min_image M x ne
  have xc : ∀ j ∈ Ω, x j ≤ x c := fun j hj => big c hc j hj
  have c0 : 0 ≤ x c := by
    by_contra h
    have : ∑ i ∈ Ω, x i < 0 := sum_neg (fun j hj => (xc j hj).trans_lt (not_le.1 h)) (card_pos.1 (by omega))
    linarith
  set P := powersetCard (k - 1) Ω
  set Z := P.filter fun S => 0 ≤ x c + ∑ j ∈ S, x j
  have cZ := one_and_rest hk x hd Z (filter_subset _ _) fun i hi S hS => by linarith [(mem_filter.1 hS).2, least i hi]
  have cP : #P = (n - 2 * k * k).choose (k - 1) := by rw [card_powersetCard, cΩ]
  -- a part `1 / k` of the subsets of `Ω` is in `Z`
  have part : #P ≤ k * #Z := by
    rcases Nat.eq_or_lt_of_le hk with rfl | k2
    · have : Z = P := filter_true_of_mem fun S hS => by
        have : S = ∅ := by simpa [P] using hS
        rw [this, sum_empty, add_zero]; exact c0
      rw [this, one_mul]
    have s : 0 ≤ ∑ S ∈ P, ∑ i ∈ S, x i := by
      have := sum_subsets Ω (k - 2) x
      rw [show k - 2 + 1 = k - 1 by omega] at this
      rw [this]; positivity
    have u : ∀ S ∈ Z, ∑ i ∈ S, x i ≤ (k - 1 : ℝ) * x c := fun S hS => by
      obtain ⟨a1, a2⟩ := mem_powersetCard.1 (mem_filter.1 hS).1
      have := sum_le_card_nsmul S x (x c) fun i hi => xc i (a1 hi)
      rwa [a2, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one] at this
    have v : ∀ S ∈ P \ Z, ∑ i ∈ S, x i < -x c := fun S hS => by
      obtain ⟨a, b⟩ := mem_sdiff.1 hS
      by_contra h
      exact b (mem_filter.2 ⟨a, by linarith [not_lt.1 h]⟩)
    have sub : Z ⊆ P := filter_subset _ _
    have e := card_sdiff_add_card_eq_card sub
    rcases (P \ Z).eq_empty_or_nonempty with h0 | h0
    · rw [h0, card_empty, zero_add] at e; nlinarith
    have t1 := sum_lt_sum_of_nonempty h0 v
    have t2 := sum_le_sum u
    rw [sum_const, nsmul_eq_mul] at t1 t2
    have t3 := sum_sdiff (f := fun S => ∑ i ∈ S, x i) sub
    have t4 : (#(P \ Z) : ℝ) * x c < #Z * ((k - 1) * x c) := by linarith
    have c1 : 0 < x c := lt_of_le_of_ne c0 fun h => by rw [← h] at t4; simp at t4
    have t5 : (#(P \ Z) : ℝ) < #Z * (k - 1) := lt_of_mul_lt_mul_right (by linarith) c0
    have e' : (#(P \ Z) : ℝ) + #Z = #P := by exact_mod_cast e
    have : (#P : ℝ) ≤ k * #Z := by linarith
    exact_mod_cast this
  have half := choose_half (M := n - 2 * k * k - 1) (r := k - 1) (a := 2 * k * k) (by
    have : 2 * (2 * k * k) * (k - 1) + (k - 1) ≤ 2 * (2 * k * k) * k + k := by
      have := Nat.mul_le_mul_left (2 * (2 * k * k)) (Nat.sub_le k 1); omega
    have : k ≤ k ^ 2 := by nlinarith
    have : 2 * (2 * k * k) * k = 4 * k ^ 3 := by ring
    omega)
  rw [show n - 2 * k * k - 1 + 2 * k * k = n - 1 by omega] at half
  have mono : (n - 2 * k * k - 1).choose (k - 1) ≤ #P := by rw [cP]; exact Nat.choose_le_choose _ (by omega)
  rw [cM] at cZ
  calc _ ≤ 2 * #P := half.trans (Nat.mul_le_mul_left 2 mono)
    _ ≤ 2 * (k * #Z) := Nat.mul_le_mul_left 2 part
    _ = 2 * k * #Z := by ring
    _ ≤ _ := cZ

end AK
