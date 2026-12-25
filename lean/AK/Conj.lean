import AK.Dual
import AK.Kinds
import KSums.Part18

/-!
# The conjecture of Ahlswede and Khachatrian from the least numbers of nonnegative `k`-sums

`Enough n k`: some `H_s` and the nonnegative `k`-sums of any numbers of total 0 have together at least as many members as there are `k`-sets. This
gives the conjecture for `n` and `k` (`ak_of_enough`). It holds if a complement of some `H_s` has the least number (`enough_down`,
`enough_up`), at `n = 2 k`, and it passes from `(n, n - k)` to `(n, k)` (`enough_mirror`).
-/

namespace AK

open Finset hiding dens
open KSums

/-- See the head of the file. -/
def Enough (n k : ℕ) : Prop := ∃ s ∈ Icc 1 k, ∀ x : Fin n → ℝ, ∑ i, x i = 0 → n.choose k ≤ #(wins k x) + #(famH n k s)

/-! ### The number `n_s` -/

/-- `n_s` is the largest `j` with `j k < n s`. -/
lemma side_iff {n k s j : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ n * s) : side n k s = j ↔ j * k < n * s ∧ n * s ≤ (j + 1) * k := by
  have k0 : (0 : ℚ) < k := by exact_mod_cast hk
  have c1 : 1 ≤ ⌈(n * s / k : ℚ)⌉₊ := Nat.one_le_ceil_iff.2 (div_pos (by exact_mod_cast hs) k0)
  have h1 : ⌈(n * s / k : ℚ)⌉₊ ≤ j + 1 ↔ n * s ≤ (j + 1) * k := by
    rw [Nat.ceil_le, div_le_iff₀ k0]; norm_cast
  have h2 : j < ⌈(n * s / k : ℚ)⌉₊ ↔ j * k < n * s := by
    rw [Nat.lt_ceil, lt_div_iff₀ k0]; norm_cast
  unfold side; rw [← h1, ← h2]; omega

lemma side_spec {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ n * s) : side n k s * k < n * s ∧ n * s ≤ (side n k s + 1) * k := (side_iff hk hs).1 rfl

/-- The first `j` points. -/
def firstPts (n j : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < j

lemma card_first {n j : ℕ} (h : j ≤ n) : #(firstPts n j) = j := by
  have : firstPts n j = (univ : Finset (Fin j)).map (Fin.castLEEmb h) := by
    ext i; simp only [firstPts, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

lemma famH_eq (n k s : ℕ) : famH n k s = (powersetCard k univ).filter fun E => s ≤ #(E ∩ firstPts n (side n k s)) := by
  unfold famH firstPts
  refine filter_congr fun E _ => ?_
  rw [inter_filter, inter_univ]

lemma side_le {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k) (hn : 1 ≤ n) : side n k s < n := by
  have := (side_spec hk (Nat.mul_pos hn hs)).1
  have h2 : n * s ≤ n * k := Nat.mul_le_mul_left n hsk
  exact lt_of_mul_lt_mul_right (this.trans_le h2) (Nat.zero_le k)

/-! ### From `Enough` to the conjecture -/

lemma famH_unmatched {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsk : s ≤ k) (hn : 1 ≤ n) : ¬Matched (famH n k s) := by
  have hj := side_le hk hs hsk hn
  have sp := (side_spec hk (Nat.mul_pos hn hs)).1
  set j := side n k s with hjs
  have cj := card_first hj.le
  refine not_matched hn (x := fun i => -(if i ∈ firstPts n j then (n : ℝ) - #(firstPts n j) else -#(firstPts n j)))
    (by rw [sum_neg_distrib, total_two, neg_zero]) fun E hE => ?_
  rw [famH_eq, mem_filter, ← hjs] at hE
  rw [sum_neg_distrib, sum_two, cj, (mem_powersetCard.1 hE.1).2, neg_lt_zero, sub_pos]
  have : k * j < #(E ∩ firstPts n j) * n := by
    calc k * j = j * k := mul_comm _ _
      _ < n * s := sp
      _ ≤ n * #(E ∩ firstPts n j) := Nat.mul_le_mul_left n hE.2
      _ = _ := mul_comm _ _
  exact_mod_cast this

/-- An unmatched family lies in the losing sets of some numbers of total 0. -/
lemma unmatched_losers {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {F : Finset (Finset (Fin n))} (hF : F ⊆ powersetCard k univ) (h : ¬Matched F) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ F ⊆ powersetCard k univ \ wins k x := by
  obtain ⟨x, hx, hE⟩ := exists_signs hk hn hF h
  refine ⟨x, hx, fun E hEF => mem_sdiff.2 ⟨hF hEF, fun hw => ?_⟩⟩
  have := (mem_filter.1 hw).2
  linarith [hE E hEF]

lemma losers_card {n k : ℕ} (x : Fin n → ℝ) : #(powersetCard k univ \ wins k x) + #(wins k x) = n.choose k := by
  have : wins k x ⊆ powersetCard k univ := filter_subset _ _
  rw [card_sdiff_add_card_eq_card this, card_powersetCard, card_univ, Fintype.card_fin]

theorem ak_of_enough {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : Enough n k) : AKAt n k := by
  obtain ⟨s, hs, h⟩ := h
  constructor
  · obtain ⟨s', hs', e⟩ := exists_mem_eq_sup (Icc 1 k) ⟨1, by simp; omega⟩ fun s => #(famH n k s)
    obtain ⟨a, b⟩ := mem_Icc.1 hs'
    exact ⟨famH n k s', filter_subset _ _, famH_unmatched hk a b hn, e.symm⟩
  · rintro c ⟨F, hF, hm, rfl⟩
    obtain ⟨x, hx, hs'⟩ := unmatched_losers hk hn hF hm
    have a := card_le_card hs'
    have b := losers_card (k := k) x
    have d := h x hx
    exact (by omega : #F ≤ #(famH n k s)).trans (le_sup (f := fun s => #(famH n k s)) hs)

/-! ### When a complement of `H_s` has the least number -/

lemma fam_card_compl {n k : ℕ} (R : Finset ℕ) (J : Finset (Fin n)) :
    #((powersetCard k univ).filter fun E : Finset (Fin n) => ¬#(E ∩ J) ∈ R) + #(fam k R J) = n.choose k := by
  unfold fam
  rw [add_comm, card_filter_add_card_filter_not, card_powersetCard, card_univ, Fintype.card_fin]

/-- "At most `s - 1` of the first `j`". -/
lemma enough_down {n k s j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) (hsk : s ≤ k) (h1 : j * k < n * s) (h2 : n * s ≤ (j + 1) * k)
    (h : ∀ J : Finset (Fin n), #J = j → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(fam k (range s) J) ≤ #(wins k x)) : Enough n k := by
  have hj := (side_iff hk (Nat.mul_pos hn hs)).2 ⟨h1, h2⟩
  have hl := side_le hk hs hsk hn
  rw [hj] at hl
  refine ⟨s, mem_Icc.2 ⟨hs, hsk⟩, fun x hx => ?_⟩
  have c := fam_card_compl (k := k) (range s) (firstPts n j)
  have e : famH n k s = (powersetCard k univ).filter fun E : Finset (Fin n) => ¬#(E ∩ firstPts n j) ∈ range s := by
    rw [famH_eq, hj]; exact filter_congr fun E _ => by simp
  rw [e]
  have := h _ (card_first hl.le) x hx
  omega

/-- "More than `r` of the last `j`", with `s = k - r`. -/
lemma enough_up {n k r j : ℕ} {R : Finset ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjn : j ≤ n) (hr : r < k) (h1 : n * r < j * k) (h2 : (j - 1) * k ≤ n * r)
    (hR : ∀ d ≤ j, d ∈ R ↔ r < d) (h : ∀ J : Finset (Fin n), #J = j → ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(fam k R J) ≤ #(wins k x)) : Enough n k := by
  have hn : 1 ≤ n := hj.trans hjn
  have a1 : (n - j) * k + j * k = n * k := by rw [← Nat.add_mul, Nat.sub_add_cancel hjn]
  have a2 : n * (k - r) + n * r = n * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hr.le]
  have a3 : (j - 1) * k + k = j * k := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  have a4 : (n - j + 1) * k = (n - j) * k + k := by ring
  have hs := (side_iff (s := k - r) (j := n - j) hk (Nat.mul_pos hn (by omega))).2 ⟨by omega, by omega⟩
  refine ⟨k - r, mem_Icc.2 ⟨by omega, by omega⟩, fun x hx => ?_⟩
  have cj : #(firstPts n (n - j))ᶜ = j := by rw [card_compl, card_first (by omega), Fintype.card_fin]; omega
  have c := fam_card_compl (k := k) R (firstPts n (n - j))ᶜ
  have e : famH n k (k - r) = (powersetCard k univ).filter fun E : Finset (Fin n) => ¬#(E ∩ (firstPts n (n - j))ᶜ) ∈ R := by
    rw [famH_eq, hs]
    refine filter_congr fun E hE => ?_
    have cE := (mem_powersetCard.1 hE).2
    have p : #(E ∩ firstPts n (n - j)) + #(E ∩ (firstPts n (n - j))ᶜ) = k := by
      rw [← sdiff_eq_inter_compl, add_comm, card_sdiff_add_card_inter, cE]
    have q : #(E ∩ (firstPts n (n - j))ᶜ) ≤ j := (card_le_card inter_subset_right).trans cj.le
    rw [hR _ q]; omega
  rw [e]
  have := h _ cj x hx
  omega

/-! ### `n = 2 k` and the mirror image -/

lemma compl_mem {n k : ℕ} (hk : k ≤ n) {S : Finset (Fin n)} (h : S ∈ powersetCard (n - k) univ) : Sᶜ ∈ powersetCard k univ :=
  mem_powersetCard.2 ⟨subset_univ _, by rw [card_compl, (mem_powersetCard.1 h).2, Fintype.card_fin]; omega⟩

/-- Of a set and its complement one wins. -/
lemma half_wins {n k : ℕ} (hn : n = 2 * k) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) : n.choose k ≤ 2 * #(wins k x) := by
  have sub : powersetCard k (univ : Finset (Fin n)) ⊆ wins k x ∪ (wins k x).image compl := fun S hS => by
    by_cases h : 0 ≤ ∑ i ∈ S, x i
    · exact mem_union_left _ (mem_filter.2 ⟨hS, h⟩)
    · refine mem_union_right _ (mem_image.2 ⟨Sᶜ, mem_filter.2 ⟨compl_mem (by omega) (by rw [show n - k = k by omega]; exact hS), ?_⟩, compl_compl S⟩)
      have := sum_add_sum_compl S x
      linarith [not_le.1 h]
  have a := card_le_card sub
  rw [card_powersetCard, card_univ, Fintype.card_fin] at a
  have b := card_union_le (wins k x) ((wins k x).image compl)
  have c := card_image_le (s := wins k x) (f := compl)
  omega

/-- The star, `s = k`. -/
lemma enough_star {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (h : ∀ x : Fin n → ℝ, ∑ i, x i = 0 → cS n k ≤ #(wins k x)) : Enough n k :=
  enough_up (r := 0) (j := 1) (R := kS.R) hk le_rfl (by omega) (by omega) (by omega) (by omega) (fun d hd => by
    interval_cases d <;> simp [kS]) fun J hJ x hx => (card_S hk hJ).le.trans (h x hx)

lemma enough_two {n k : ℕ} (hk : 1 ≤ k) (hn : n = 2 * k) : Enough n k :=
  enough_star hk (by omega) fun x hx => by
    have a := half_wins hn x hx
    have e := star_frac (n := n) hk (by omega)
    have : (2 * cS n k : ℝ) = n.choose k := by
      have k0 : (0 : ℝ) < k := by exact_mod_cast hk
      unfold cS; rw [e, hn]; push_cast; field_simp
    have : 2 * cS n k = n.choose k := by exact_mod_cast this
    omega

/-- The number of sets with at least `s` points in `J` depends on `J` by its size only. -/
lemma card_pts {n k s : ℕ} {I J : Finset (Fin n)} (h : #I = #J) :
    #((powersetCard k univ).filter fun E : Finset (Fin n) => s ≤ #(E ∩ I)) = #((powersetCard k univ).filter fun E : Finset (Fin n) => s ≤ #(E ∩ J)) := by
  obtain ⟨τ, hτ⟩ := exists_perm h
  refine card_bij (fun E _ => E.map τ.toEmbedding) (fun E hE => ?_) (fun E _ E' _ he => map_injective _ he) fun E hE => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hE
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, (mem_powersetCard.1 h1).2]⟩, ?_⟩
    rw [← hτ, ← map_inter, card_map]; exact h2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hE
    have e : (E.map τ.symm.toEmbedding).map τ.toEmbedding = E := by ext a; simp [mem_map_equiv]
    refine ⟨E.map τ.symm.toEmbedding, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_map, (mem_powersetCard.1 h1).2]⟩, ?_⟩, e⟩
    rw [← hτ] at h2; nth_rw 1 [← e] at h2
    rwa [← map_inter, card_map] at h2

/-- **The mirror image**: complements of sets, and all signs reversed. -/
theorem enough_mirror {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (h2 : n ≤ 2 * k) (h : Enough n (n - k)) : Enough n k := by
  obtain ⟨s', hs', h⟩ := h
  obtain ⟨s1, s2⟩ := mem_Icc.1 hs'
  set k' := n - k with hk'
  have k1 : 1 ≤ k' := by omega
  have hn : 1 ≤ n := by omega
  set a := side n k' s' with ha
  obtain ⟨p1, p2⟩ := side_spec k1 (Nat.mul_pos hn s1)
  rw [← ha] at p1 p2
  have an : a < n := side_le k1 s1 s2 hn
  -- `s' ≤ a` and the number `s`
  have nk : n = k + k' := by omega
  have sa : s' ≤ a := by
    by_contra hc
    have : (a + 1) * k' ≤ s' * k' := Nat.mul_le_mul_right k' (by omega)
    nlinarith [Nat.mul_pos hk s1]
  have ask : a < k + s' := by
    by_contra hc
    have : (k + s') * k' ≤ a * k' := Nat.mul_le_mul_right k' (by omega)
    have : k * s' ≤ k * k' := Nat.mul_le_mul_left k s2
    nlinarith
  refine ⟨k + s' - a, mem_Icc.2 ⟨by omega, by omega⟩, fun x hx => ?_⟩
  have sd : side n k (k + s' - a) = n - a := by
    refine (side_iff hk (Nat.mul_pos hn (by omega))).2 ?_
    obtain ⟨c, hc⟩ : ∃ c, k + s' - a = c := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, n - a = d := ⟨_, rfl⟩
    rw [hc, hd]
    have e1 : (c : ℤ) = k + s' - a := by omega
    have e2 : (d : ℤ) = n - a := by omega
    have e3 : (n : ℤ) = k + k' := by omega
    have q1 : (a * k' : ℤ) < n * s' := by exact_mod_cast p1
    have q2 : (n * s' : ℤ) ≤ (a + 1) * k' := by exact_mod_cast p2
    have q3 : (k' : ℤ) ≤ k := by omega
    constructor
    · have : (d * k : ℤ) < n * c := by rw [e1, e2, e3] at *; nlinarith
      exact_mod_cast this
    · have : (n * c : ℤ) ≤ (d + 1) * k := by rw [e1, e2, e3] at *; nlinarith
      exact_mod_cast this
  have H := h (fun i => -x i) (by rw [sum_neg_distrib, hx, neg_zero])
  -- the winning sets
  have w : #(wins k' fun i => -x i) = #(wins k x) := by
    refine card_bij (fun S _ => Sᶜ) (fun S hS => ?_) (fun S _ S' _ he => compl_injective he) fun S hS => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hS
      refine mem_filter.2 ⟨compl_mem hkn.le h1, ?_⟩
      rw [sum_neg_distrib] at h2; have := sum_add_sum_compl S x; linarith
    · obtain ⟨h1, h2⟩ := mem_filter.1 hS
      refine ⟨Sᶜ, mem_filter.2 ⟨compl_mem (by omega) (by rw [show n - k' = k by omega]; exact h1), ?_⟩, compl_compl S⟩
      rw [sum_neg_distrib]; have := sum_add_sum_compl S x; linarith
  have f : #(famH n k' s') = #(famH n k (k + s' - a)) := by
    rw [famH_eq, famH_eq, sd, ← ha, card_pts (I := firstPts n (n - a)) (J := (firstPts n a)ᶜ) (by
      rw [card_first (by omega), card_compl, card_first an.le, Fintype.card_fin])]
    have key : ∀ S : Finset (Fin n), #S = k' → #(Sᶜ ∩ (firstPts n a)ᶜ) + a = k + #(S ∩ firstPts n a) := fun S hS => by
      rw [← compl_union, card_compl, Fintype.card_fin]
      have u := card_union_add_card_inter S (firstPts n a)
      rw [card_first an.le, hS] at u
      have := card_le_univ (S ∪ firstPts n a)
      rw [Fintype.card_fin] at this
      omega
    refine card_bij (fun S _ => Sᶜ) (fun S hS => ?_) (fun S _ S' _ he => compl_injective he) fun S hS => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hS
      refine mem_filter.2 ⟨compl_mem hkn.le h1, ?_⟩
      have := key S (mem_powersetCard.1 h1).2; omega
    · obtain ⟨h1, h2⟩ := mem_filter.1 hS
      have h1' : Sᶜ ∈ powersetCard k' univ := compl_mem (by omega) (by rw [show n - k' = k by omega]; exact h1)
      refine ⟨Sᶜ, mem_filter.2 ⟨h1', ?_⟩, compl_compl S⟩
      have := key Sᶜ (mem_powersetCard.1 h1').2; rw [compl_compl] at this; omega
  rw [w, f] at H
  rwa [show n.choose k' = n.choose k from Nat.choose_symm hkn.le] at H

end AK
