import AKAll
import AK.Printed

/-!
# The conjecture as printed, and two short additions

Written by a separate AI session, which wrote no other part of this proof: `Printed.conj1_large` derives Conjecture 1 as printed (`AK/Printed.lean`) from `AK.akLargeAll`. `AK.largest_converse` is the converse of
`AK.LargestBelow`, and `AK.admitted_Q` says that the admitted kinds satisfy the condition of the stability theorem.
-/

open Finset

namespace Printed

/-- The 0-1 vector of a set. -/
def ind {n : ℕ} (E : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ E then 1 else 0

lemma ind_inj {n : ℕ} : Function.Injective (ind (n := n)) := fun E E' h => by
  ext i; have := congrFun h i; simp only [ind] at this; by_cases a : i ∈ E <;> by_cases b : i ∈ E' <;> simp_all

lemma ind_mem {n k : ℕ} {E : Finset (Fin n)} (h : #E = k) : ind E ∈ V n k :=
  ⟨fun i => by unfold ind; split_ifs <;> simp, by simp [ind, h]⟩

lemma exists_ind {n k : ℕ} {v : Fin n → ℝ} (h : v ∈ V n k) : ∃ E : Finset (Fin n), #E = k ∧ ind E = v := by
  classical
  refine ⟨univ.filter fun i => v i = 1, ?_, ?_⟩
  · have : (∑ i, v i) = ∑ i, if v i = 1 then (1 : ℝ) else 0 := sum_congr rfl fun i _ => by rcases h.1 i with e | e <;> simp [e]
    have h2 := h.2; rw [this] at h2; simp at h2; exact_mod_cast h2
  · ext i; rcases h.1 i with e | e <;> simp [ind, e]

/-- The package's `Matched` is the negation of cone independence, for the 0-1 vectors of the family. -/
lemma matched_iff {n : ℕ} (F : Finset (Finset (Fin n))) : AK.Matched F ↔ ¬Indep (ind '' (F : Set (Finset (Fin n)))) := by
  classical
  unfold Indep; rw [not_not]
  constructor
  · rintro ⟨w, w0, w1⟩
    refine ⟨F.image ind, fun a => if h : ∃ E, ind E = a then w h.choose else 0, by simp, fun a ha => ?_, ?_⟩
    · obtain ⟨E, hE, rfl⟩ := mem_image.1 ha
      have h : ∃ E', ind E' = ind E := ⟨E, rfl⟩
      beta_reduce; rw [dite_eq_left h, ind_inj h.choose_spec]; exact w0 E hE
    · rw [sum_image fun a _ b _ h => ind_inj h]
      ext i
      rw [Finset.sum_apply, ← w1 i, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      have h : ∃ E', ind E' = ind E := ⟨E, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [dite_eq_left h, ind_inj h.choose_spec]; simp [ind]
  · rintro ⟨t, c, ht, c0, e⟩
    refine ⟨fun E => if ind E ∈ t then c (ind E) else 0, fun E _ => ?_, fun i => ?_⟩
    · dsimp only; split_ifs with h; exacts [c0 _ h, le_rfl]
    · have e := congrFun e i
      rw [Finset.sum_apply] at e; rw [← e]
      have ht' : t = (F.filter fun E => ind E ∈ t).image ind := by
        ext a; simp only [mem_image, mem_filter]
        exact ⟨fun h => by obtain ⟨E, hE, rfl⟩ := ht h; exact ⟨E, ⟨hE, h⟩, rfl⟩, by rintro ⟨E, ⟨-, h⟩, rfl⟩; exact h⟩
      conv_rhs => rw [ht']
      rw [sum_image fun a _ b _ h => ind_inj h, sum_filter, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases a : i ∈ E <;> by_cases b : ind E ∈ t <;> simp [a, b, ind]

lemma side_eq (n k s : ℕ) : AK.side n k s = ⌈(n * s : ℝ) / k⌉₊ - 1 := by
  unfold AK.side; congr 1
  refine eq_of_forall_ge_iff fun m => ?_
  rw [Nat.ceil_le, Nat.ceil_le]
  constructor <;> intro h
  · have : (((n * s : ℚ) / k : ℚ) : ℝ) ≤ ((m : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; exact this
  · have : (((n * s : ℚ) / k : ℚ) : ℝ) ≤ ((m : ℚ) : ℝ) := by push_cast; exact h
    exact_mod_cast this

/-- The cardinality of the package's `famH` is the binomial sum of the paper. -/
lemma famH_card {n k s : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) (hsk : s ≤ k) : #(AK.famH n k s) = Hs n k s := by
  classical
  have hj := AK.side_le hk hs hsk hn
  rw [AK.famH_eq]
  unfold Hs; rw [← side_eq]
  set j := AK.side n k s
  have cj := AK.card_first hj.le
  have e : ((powersetCard k univ).filter fun E : Finset (Fin n) => s ≤ #(E ∩ AK.firstPts n j)) =
      (range (k - s + 1)).biUnion fun i => (powersetCard (s + i) (AK.firstPts n j) ×ˢ powersetCard (k - s - i) (AK.firstPts n j)ᶜ).image fun p => p.1 ∪ p.2 := by
    ext E; simp only [mem_filter, mem_powersetCard, mem_biUnion, mem_range, mem_image, mem_product, subset_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      have le : #(E ∩ AK.firstPts n j) ≤ k := h1 ▸ card_le_card inter_subset_left
      have p : #(E ∩ (AK.firstPts n j)ᶜ) + #(E ∩ AK.firstPts n j) = k := by rw [← sdiff_eq_inter_compl, card_sdiff_add_card_inter, h1]
      exact ⟨#(E ∩ AK.firstPts n j) - s, by omega, E ∩ AK.firstPts n j, E ∩ (AK.firstPts n j)ᶜ,
        ⟨⟨inter_subset_right, by omega⟩, inter_subset_right, by omega⟩, by rw [← inter_union_distrib_left, union_compl, inter_univ]⟩
    · rintro ⟨i, hi, A, B, ⟨⟨a1, a2⟩, b1, b2⟩, rfl⟩
      have d : Disjoint A B := disjoint_of_subset_left a1 (disjoint_of_subset_right b1 disjoint_compl_right)
      refine ⟨by rw [card_union_of_disjoint d]; omega, ?_⟩
      have : A ⊆ (A ∪ B) ∩ AK.firstPts n j := subset_inter subset_union_left a1
      have := card_le_card this; omega
  have inter : ∀ A B : Finset (Fin n), A ⊆ AK.firstPts n j → B ⊆ (AK.firstPts n j)ᶜ → (A ∪ B) ∩ AK.firstPts n j = A ∧ (A ∪ B) ∩ (AK.firstPts n j)ᶜ = B := fun A B a b => by
    constructor <;> ext x <;> have a := @a x <;> have b := @b x <;> simp only [mem_inter, mem_union, mem_compl] at * <;> tauto
  rw [e, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injOn, card_product, card_powersetCard, card_powersetCard, card_compl, cj, Fintype.card_fin]
    rintro ⟨A, B⟩ h ⟨A', B'⟩ h' he
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h h'
    simp only at he
    have q := inter A B h.1.1 h.2.1; have q' := inter A' B' h'.1.1 h'.2.1
    rw [he] at q
    exact Prod.ext (q.1.symm.trans q'.1) (q.2.symm.trans q'.2)
  · intro i _ i' _ ne
    refine disjoint_left.2 fun E h h' => ne ?_
    simp only [mem_image, mem_product, mem_powersetCard, Prod.exists] at h h'
    obtain ⟨A, B, ⟨⟨a1, a2⟩, b1, -⟩, rfl⟩ := h
    obtain ⟨A', B', ⟨⟨a1', a2'⟩, b1', -⟩, he⟩ := h'
    have q := (inter A B a1 b1).1; have q' := (inter A' B' a1' b1').1
    rw [he, q] at q'; rw [q'] at a2; omega

/-- **The statement `AKAt` of the package gives Conjecture 1 as printed.** -/
theorem conj1_of_AKAt {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : AK.AKAt n k) : Conj1 n k := by
  classical
  obtain ⟨⟨F, hF, hm, hc⟩, up⟩ := h
  have ne : (Icc 1 k).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨s, hs, es⟩ := exists_mem_eq_sup (Icc 1 k) ne fun s => #(AK.famH n k s)
  obtain ⟨s1, s2⟩ := mem_Icc.1 hs
  have es' := es; rw [famH_card hk hn s1 s2] at es'
  constructor
  · intro A hA hi
    -- the family of supports
    have fin : A = ind '' ((univ.filter fun E : Finset (Fin n) => ind E ∈ A : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
      ext a; constructor
      · intro ha; obtain ⟨E, -, rfl⟩ := exists_ind (hA ha); exact ⟨E, by simpa using ha, rfl⟩
      · rintro ⟨E, hE, rfl⟩; simpa using hE
    set G := univ.filter fun E : Finset (Fin n) => ind E ∈ A
    refine ⟨s, s1, s2, ?_⟩
    rw [fin, Set.ncard_image_of_injective _ ind_inj, Set.ncard_coe_finset, ← es']
    refine up ⟨G, fun E hE => mem_powersetCard.2 ⟨subset_univ _, ?_⟩, fun hM => ?_, rfl⟩
    · have := (hA (mem_filter.1 hE).2).2; simp [ind] at this; exact_mod_cast this
    · rw [matched_iff, ← fin] at hM; exact hM hi
  · refine ⟨ind '' (F : Set (Finset (Fin n))), ?_, by rwa [matched_iff, not_not] at hm, ⟨s, s1, s2, ?_⟩, fun t t1 t2 => ?_⟩
    · rintro _ ⟨E, hE, rfl⟩; exact ind_mem (mem_powersetCard.1 (hF hE)).2
    · rw [Set.ncard_image_of_injective _ ind_inj, Set.ncard_coe_finset, hc, es']
    · rw [Set.ncard_image_of_injective _ ind_inj, Set.ncard_coe_finset, hc, ← famH_card hk hn t1 t2]
      exact le_sup (f := fun s => #(AK.famH n k s)) (mem_Icc.2 ⟨t1, t2⟩)

/-- **Conjecture 1 for all large `k` and all `n > k`.** -/
theorem conj1_large : Conj1Large := by
  obtain ⟨K, H⟩ := AK.akLargeAll
  exact ⟨K + 1, fun k hk n hn => conj1_of_AKAt (by omega) (by omega) (H k (by omega) n hn)⟩

end Printed

namespace AK

open KSums

/-- Below `3 k`: the complement of an admitted family of least count IS a largest family (the converse of `LargestBelow`). -/
theorem largest_converse : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 2 * k < n → n < 3 * k → ∀ τ ∈ admitted n k, ∀ J : Finset (Fin n), #J = τ.j → #(fam k τ.R J) = least n k →
    ¬Matched (powersetCard k univ \ fam k τ.R J) ∧ #(powersetCard k univ \ fam k τ.R J) = (Icc 1 k).sup fun s => #(famH n k s) := by
  obtain ⟨K, H⟩ := exactTwoFourAll
  obtain ⟨L, A⟩ := akLargeAll
  refine ⟨K + L + 1, fun k hk n h2 h3 τ hτ J hJ hc => ?_⟩
  obtain ⟨e1, -, e3, -⟩ := H k (by omega) n h2 (by omega)
  obtain ⟨⟨F, hF, hm, hF'⟩, up⟩ := A k (by omega) n (by omega)
  obtain ⟨x, hx, hw⟩ := e3 τ hτ J hJ
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have U : ¬Matched (powersetCard k univ \ fam k τ.R J) := by
    refine not_matched (by omega) (x := fun i => x i - (∑ j, x j) / n) ?_ fun E hE => ?_
    · rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
    · obtain ⟨a, b⟩ := mem_sdiff.1 hE
      rw [← hw] at b
      have : ∑ i ∈ E, x i < 0 := by by_contra hc; exact b (mem_filter.2 ⟨a, not_lt.1 hc⟩)
      rw [sum_sub_distrib, sum_const, (mem_powersetCard.1 a).2, nsmul_eq_mul]
      have : 0 ≤ (k : ℝ) * ((∑ j, x j) / n) := by positivity
      linarith
  refine ⟨U, le_antisymm (up ⟨_, sdiff_subset, U, rfl⟩) ?_⟩
  obtain ⟨y, hy, sub⟩ := unmatched_losers (by omega) (by omega) hF hm
  have c1 := losers_card (k := k) x
  have c2 := losers_card (k := k) y
  have c3 := card_le_card sub
  have c4 := e1 y hy.ge
  rw [hw, hc] at c1
  rw [← hF']; omega

/-- All kinds in `admitted` satisfy the condition of the stability theorem, where that theorem applies. -/
theorem admitted_Q {n k : ℕ} (hk : 6 ≤ k) (h2 : 2 * k < n) (h4 : n < 4 * k) : ∀ τ ∈ admitted n k, τ.Q n k := by
  intro τ hτ
  unfold admitted at hτ
  split_ifs at hτ <;> simp only [mem_insert, mem_singleton] at hτ <;> rcases hτ with rfl | rfl | rfl <;>
    first
    | exact Q_S (by omega) | exact Q_T (by omega) | exact Q_P (by omega) | exact Q_Z (by omega) (by omega) (by omega) (by omega)
    | exact Q_M (by omega) (by omega) (by omega) (by omega) | exact Q_A (by omega) (by omega) (by omega) (by omega)

end AK
