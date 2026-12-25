import AKAll

/-!
# Short statements of the paper that the main proof does not need in this form

The bound for bits without a gap, the complements of the families `H_s`, and what is special about the number `n_s`.
-/

namespace AK

open Finset hiding dens
open KSums

/-- **The bound for bits**: at every bias in `(1/3, 1/2)` a signed halfspace through the mean has probability at least `low p`. -/
theorem low_le_half (p : ℝ) (h1 : 1 / 3 < p) (h2 : p < 1 / 2) (m : ℕ) (a : Fin m → ℝ) : low p ≤ prodP p (Half p a) := by
  obtain ⟨κ, hκ, H⟩ := closed
  rw [part10.total]
  rcases H p h1 h2 (List.ofFn a) with c | ⟨τ, hτ, hz⟩
  · linarith
  · exact (low_le_prob h1 h2 hτ).trans (hz.le h1 h2 hκ.le)

variable {n k : ℕ}

/-! ### The complements of the families `H_s` -/

theorem side_pos (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) : 1 ≤ side n k s := by
  obtain ⟨-, b⟩ := side_spec (n := n) (s := s) hk (Nat.mul_pos (by omega) hs)
  by_contra h
  rw [show side n k s = 0 by omega, zero_add, one_mul] at b
  have := Nat.le_mul_of_pos_right n hs
  omega

/-- `n_s` is the only integer `j` with `j k < n s ≤ (j + 1) k`. -/
theorem side_unique (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) : j = side n k s ↔ j * k < n * s ∧ n * s ≤ (j + 1) * k :=
  eq_comm.trans (side_iff hk (Nat.mul_pos (by omega) hs))

/-- The complement of `H_s`: the `k`-sets with at most `s - 1` of the first `n_s` points. -/
theorem compl_famH_few (s : ℕ) : powersetCard k (univ : Finset (Fin n)) \ famH n k s = fam k (range s) (univ.filter fun i : Fin n => (i : ℕ) < side n k s) := by
  ext E
  rw [famH_eq]
  simp only [firstPts, fam, mem_sdiff, mem_filter, mem_range]
  constructor
  · exact fun h => ⟨h.1, not_le.1 fun c => h.2 (mem_filter.2 ⟨h.1, c⟩)⟩
  · exact fun h => ⟨h.1, fun c => absurd (mem_filter.1 c).2 (not_le.2 h.2)⟩

lemma card_last {j : ℕ} (h : j ≤ n) : #(univ.filter fun i : Fin n => j ≤ (i : ℕ)) = n - j := by
  have e : (univ.filter fun i : Fin n => j ≤ (i : ℕ)) = (firstPts n j)ᶜ := by ext i; simp [firstPts]
  rw [e, card_compl, card_first h, Fintype.card_fin]

/-- The complement of `H_s`, with `r = k - s`: the `k`-sets with more than `r` of the other points. Their number is the least `j` with `n r < j k`. -/
theorem compl_famH_many (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    (powersetCard k (univ : Finset (Fin n)) \ famH n k s =
      (powersetCard k univ).filter fun E => k - s < #(E ∩ univ.filter fun i : Fin n => side n k s ≤ (i : ℕ))) ∧
    IsLeast {j : ℕ | n * (k - s) < j * k} #(univ.filter fun i : Fin n => side n k s ≤ (i : ℕ)) := by
  have hl := side_le hk hs hsk (by omega : 1 ≤ n)
  obtain ⟨a, b⟩ := side_spec (n := n) (s := s) hk (Nat.mul_pos (by omega) hs)
  constructor
  · rw [compl_famH_few]
    refine filter_congr fun E hE => ?_
    have e : (univ.filter fun i : Fin n => side n k s ≤ (i : ℕ)) = (univ.filter fun i : Fin n => (i : ℕ) < side n k s)ᶜ := by ext i; simp
    have p : #(E ∩ univ.filter fun i : Fin n => (i : ℕ) < side n k s) + #(E ∩ univ.filter fun i : Fin n => side n k s ≤ (i : ℕ)) = k := by
      rw [e, ← sdiff_eq_inter_compl, add_comm, card_sdiff_add_card_inter, (mem_powersetCard.1 hE).2]
    rw [mem_range]; omega
  · rw [card_last hl.le]
    generalize side n k s = j at a b hl
    have e1 : n * (k - s) + n * s = n * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hsk]
    have e2 : (n - j) * k + j * k = n * k := by rw [← Nat.add_mul, Nat.sub_add_cancel hl.le]
    refine ⟨by change n * (k - s) < (n - j) * k; omega, fun i hi => ?_⟩
    change n * (k - s) < i * k at hi
    by_contra hc
    have h3 : (i + j + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    have h4 : (i + j + 1) * k = i * k + (j + 1) * k := by ring
    omega

/-- The complement of `H_s` is the family of the nonnegative `k`-sums of some numbers of total 0. -/
theorem compl_famH_wins (hk : 1 ≤ k) (hkn : k < n) {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ powersetCard k univ \ famH n k s = wins k x := by
  have hl := side_le hk hs hsk (by omega : 1 ≤ n)
  obtain ⟨a, b⟩ := side_spec (n := n) (s := s) hk (Nat.mul_pos (by omega) hs)
  rw [compl_famH_few]
  obtain ⟨x, hx, e⟩ := occurs_down (k := k) (τ := ⟨side n k s, range s⟩) (card_first hl.le) fun r _ => by
    change r ∈ range s ↔ r * n ≤ k * side n k s
    rw [mem_range]
    generalize side n k s = j at a b
    constructor
    · intro h
      have h1 : (r + 1) * n ≤ s * n := Nat.mul_le_mul_right n h
      nlinarith
    · intro h
      by_contra hc
      have h1 : s * n ≤ r * n := Nat.mul_le_mul_right n (not_lt.1 hc)
      nlinarith
  exact ⟨x, hx, e.symm⟩

/-- Two families of one kind differ by a permutation of the points. -/
lemma perm_fam (R : Finset ℕ) {I J : Finset (Fin n)} (h : #I = #J) :
    ∃ σ : Equiv.Perm (Fin n), (fam k R I).image (fun E => E.map σ.toEmbedding) = fam k R J := by
  obtain ⟨σ, hI⟩ := exists_perm h
  have key : ∀ E : Finset (Fin n), E ∈ fam k R I ↔ E.map σ.toEmbedding ∈ fam k R J := fun E => by
    unfold fam
    rw [mem_filter, mem_filter, mem_powersetCard_univ, mem_powersetCard_univ, card_map, ← hI, ← map_inter, card_map]
  refine ⟨σ, ?_⟩
  ext E
  rw [mem_image]
  constructor
  · rintro ⟨F, hF, rfl⟩; exact (key F).1 hF
  · intro hE
    have e' : (E.map σ.symm.toEmbedding).map σ.toEmbedding = E := by
      rw [map_map]; ext y; simp
    exact ⟨E.map σ.symm.toEmbedding, (key _).2 (by rwa [e']), e'⟩

/-- "`F` is, up to a permutation of the points, the complement of some `H_s`." -/
def ComplOfH (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ s ∈ Icc 1 k, ∃ σ : Equiv.Perm (Fin n), F.image (fun E => E.map σ.toEmbedding) = powersetCard k univ \ famH n k s

lemma compl_down (hk : 1 ≤ k) (hkn : k < n) {τ : Kind} {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hR : τ.R = range s) (h1 : τ.j * k < n * s) (h2 : n * s ≤ (τ.j + 1) * k)
    {J : Finset (Fin n)} (hJ : #J = τ.j) : ComplOfH k (fam k τ.R J) := by
  have e := (side_unique hk hkn hs τ.j).2 ⟨h1, h2⟩
  have hl := side_le hk hs hsk (by omega : 1 ≤ n)
  refine ⟨s, mem_Icc.2 ⟨hs, hsk⟩, ?_⟩
  rw [compl_famH_few, hR]
  exact perm_fam _ (hJ.trans (e.trans (card_first hl.le).symm))

lemma compl_up (hk : 1 ≤ k) (hkn : k < n) {τ : Kind} {r : ℕ} (hr : r < k) (hR : ∀ d ≤ τ.j, d ∈ τ.R ↔ r < d) (h1 : n * r < τ.j * k) (h2 : (τ.j - 1) * k ≤ n * r)
    {J : Finset (Fin n)} (hJ : #J = τ.j) : ComplOfH k (fam k τ.R J) := by
  obtain ⟨a, b⟩ := compl_famH_many hk hkn (s := k - r) (by omega) (Nat.sub_le k r)
  rw [show k - (k - r) = r by omega] at a b
  have c : #(univ.filter fun i : Fin n => side n k (k - r) ≤ (i : ℕ)) = τ.j := by
    refine le_antisymm (b.2 h1) ?_
    by_contra hc
    have h3 := b.1
    change n * r < _ * k at h3
    have := Nat.mul_le_mul_right k (show #(univ.filter fun i : Fin n => side n k (k - r) ≤ (i : ℕ)) ≤ τ.j - 1 by omega)
    omega
  refine ⟨k - r, mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  obtain ⟨σ, hσ⟩ := perm_fam (k := k) τ.R (hJ.trans c.symm)
  refine ⟨σ, hσ.trans ?_⟩
  rw [a]
  exact filter_congr fun E _ => hR _ ((card_le_card inter_subset_right).trans c.le)

/-- For `2 k < n < 4 k` every family of an admitted kind is, up to a permutation of the points, the complement of some `H_s`. -/
theorem admitted_compl (hk : 1 ≤ k) (h2 : 2 * k < n) (h4 : n < 4 * k) {τ : Kind} (hτ : τ ∈ admitted n k) {J : Finset (Fin n)} (hJ : #J = τ.j) :
    ∃ s ∈ Icc 1 k, ∃ σ : Equiv.Perm (Fin n), (fam k τ.R J).image (fun E => E.map σ.toEmbedding) = powersetCard k univ \ famH n k s := by
  change ComplOfH k (fam k τ.R J)
  have hkn : k < n := by omega
  have S : τ = kS → ComplOfH k (fam k τ.R J) := fun e => by
    subst e; refine compl_up hk hkn (r := 0) (by omega) (fun d hd => ?_) (by change n * 0 < 1 * k; omega) (by change (1 - 1) * k ≤ n * 0; omega) hJ
    change d ≤ 1 at hd; change d ∈ ({1} : Finset ℕ) ↔ 0 < d; interval_cases d <;> simp
  have T : n < 3 * k → τ = kT → ComplOfH k (fam k τ.R J) := fun h e => by
    subst e; refine compl_up hk hkn (r := 1) (by omega) (fun d hd => ?_) (by change n * 1 < 3 * k; omega) (by change (3 - 1) * k ≤ n * 1; omega) hJ
    change d ≤ 3 at hd; change d ∈ ({2, 3} : Finset ℕ) ↔ 1 < d; interval_cases d <;> simp
  have Z : n < 3 * k → τ = kZ → ComplOfH k (fam k τ.R J) := fun h e => by
    subst e; exact compl_down hk hkn (s := 1) le_rfl hk (by decide) (by change 2 * k < n * 1; omega) (by change n * 1 ≤ (2 + 1) * k; omega) hJ
  unfold admitted at hτ
  split_ifs at hτ with c1 c2 c3 c4 <;> simp only [mem_insert, mem_singleton] at hτ
  · rcases hτ with e | e
    · exact S e
    · subst e; exact compl_down hk hkn (s := 1) le_rfl hk (by decide) (by change 3 * k < n * 1; omega) (by change n * 1 ≤ (3 + 1) * k; omega) hJ
  · exact S hτ
  · rcases hτ with e | e | e
    · exact T (by omega) e
    · subst e; exact compl_down hk hkn (s := 2) (by omega) (by omega) (by decide) (by change 5 * k < n * 2; omega) (by change n * 2 ≤ (5 + 1) * k; omega) hJ
    · exact Z (by omega) e
  · rcases hτ with e | e
    · exact T (by omega) e
    · exact Z (by omega) e
  · rcases hτ with e | e | e
    · exact T (by omega) e
    · subst e; refine compl_up hk hkn (r := 2) (by omega) (fun d hd => ?_) (by change n * 2 < 5 * k; omega) (by change (5 - 1) * k ≤ n * 2; omega) hJ
      change d ≤ 5 at hd; change d ∈ ({3, 4, 5} : Finset ℕ) ↔ 2 < d; interval_cases d <;> simp
    · exact Z (by omega) e

/-- The same for full stars and every `n > k`. -/
theorem star_compl (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    ∃ s ∈ Icc 1 k, ∃ σ : Equiv.Perm (Fin n), (KSums.star k i).image (fun E => E.map σ.toEmbedding) = powersetCard k univ \ famH n k s := by
  change ComplOfH k (KSums.star k i)
  rw [star_eq]
  refine compl_up (τ := kS) hk hkn (r := 0) (by omega) (fun d hd => ?_) (by change n * 0 < 1 * k; omega) (by change (1 - 1) * k ≤ n * 0; omega) (card_singleton i)
  change d ≤ 1 at hd; change d ∈ ({1} : Finset ℕ) ↔ 0 < d; interval_cases d <;> simp

/-! ### Full stars -/

/-- For `1 ≤ k < n` every full star is the family of the nonnegative `k`-sums of some numbers of total 0. -/
theorem star_attained (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) : ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ wins k x = KSums.star k i := by
  rw [star_eq]
  refine occurs_up (τ := kS) (card_singleton i) fun r hr => ?_
  change r ≤ 1 at hr; change r ∈ ({1} : Finset ℕ) ↔ k * 1 ≤ r * n
  interval_cases r <;> simp <;> omega

/-- A full star has `C(n - 1, k - 1)` members. -/
theorem card_star (hk : 1 ≤ k) (i : Fin n) : #(KSums.star k i) = (n - 1).choose (k - 1) := by
  rw [star_eq]; exact card_S hk (card_singleton i)

/-- For large `k` and every `n ≥ 4 k` the least number of nonnegative `k`-sums of `n` numbers of nonnegative total is `C(n - 1, k - 1)`. -/
theorem star_least : ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ, 4 * k ≤ n → IsLeast {c | ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = c} ((n - 1).choose (k - 1)) := by
  obtain ⟨K, H⟩ := starLarge
  refine ⟨K + 1, fun k hk n hn => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := star_attained (n := n) (k := k) (by omega) (by omega) ⟨0, by omega⟩
    exact ⟨x, hx.ge, by rw [e, card_star (by omega)]⟩
  · rintro c ⟨x, hx, rfl⟩
    exact (H k (by omega) n hn x hx).1

/-! ### The number `n_s` and the condition `Q` -/

/-- The kind of the complement of `H_s` satisfies the condition of the stability theorem, if `n_s < n - k`. -/
theorem Q_side (h2 : 2 * k ≤ n) (hk : 1 ≤ k) {s : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (h : side n k s < n - k) : (⟨side n k s, range s⟩ : Kind).Q n k :=
  Q_down h2 (by omega) hsk (side_spec hk (Nat.mul_pos (by omega) hs)).2

/-- For `n ≥ 2 k`, `1 ≤ s ≤ k` and every `j < n - k`: the kind "at most `s - 1` of `j` points" satisfies the condition of the stability theorem exactly if `n s ≤ (j + 1) k`. -/
theorem Q_iff (h2 : 2 * k ≤ n) {s j : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hj : j < n - k) : (⟨j, range s⟩ : Kind).Q n k ↔ n * s ≤ (j + 1) * k := by
  refine ⟨fun h => ?_, Q_down h2 (by omega) hsk⟩
  have hjs : s ≤ j + 1 := by
    by_contra hc
    obtain ⟨⟨e, he, le, -⟩, -⟩ := h 0 (mem_range.2 hs) (Nat.zero_le _)
    change e ≤ j - 0 at le
    exact he (mem_range.2 (by omega))
  obtain ⟨-, e, he, -, hle⟩ := h (s - 1) (mem_range.2 (by omega)) (by change s - 1 ≤ j; omega)
  change (e : ℝ) ≤ (k - e) / (n - j - k + (s - 1 : ℕ)) * (j - (s - 1) : ℕ) at hle
  have he : s ≤ e := not_lt.1 fun c => he (mem_range.2 c)
  have eR : (s : ℝ) ≤ e := by exact_mod_cast he
  have nR : (j + k + 1 : ℝ) ≤ n := by exact_mod_cast (by omega : j + k + 1 ≤ n)
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [Nat.cast_sub (by omega : s - 1 ≤ j), Nat.cast_sub hs, Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hle
  have k1 : (s : ℝ) * (n - k) ≤ e * (n - k) := mul_le_mul_of_nonneg_right eR (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have : (n * s : ℝ) ≤ (j + 1) * k := by nlinarith
  exact_mod_cast this

/-- So among the `j < n - k`, `n_s` is the only one for which "at most `s - 1` of `j` points" satisfies `Q` and `j k < n s`. -/
theorem side_iff_Q (h2 : 2 * k ≤ n) {s j : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hj : j < n - k) :
    j = side n k s ↔ (⟨j, range s⟩ : Kind).Q n k ∧ j * k < n * s := by
  rw [Q_iff h2 hs hsk hj, side_unique (by omega) (by omega) hs, and_comm]

/-- If "at most `s - 1` points of `J`" is the family of the nonnegative `k`-sums for equal negative numbers on `J` and equal numbers elsewhere, of total 0,
then `#J k < n s`. (Some `k`-set has exactly `s` points in `J`.) -/
theorem card_lt_of_wins {s : ℕ} {J : Finset (Fin n)} (hsk : s ≤ k) (hsJ : s ≤ #J) (hJ : k - s ≤ n - #J) {c d : ℝ} (hc : 0 < c)
    (h0 : ∑ i, (if i ∈ J then -c else d) = 0) (hw : wins k (fun i => if i ∈ J then -c else d) = fam k (range s) J) : #J * k < n * s := by
  have sm : ∀ S : Finset (Fin n), ∑ i ∈ S, (if i ∈ J then -c else d) = #(S ∩ J) * -c + (#S - #(S ∩ J)) * d := fun S => by
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter, filter_notMem_eq_sdiff, ← card_sdiff_add_card_inter S J]
    push_cast; ring
  obtain ⟨A, hA, cA⟩ := exists_subset_card_eq hsJ
  obtain ⟨B, hB, cB⟩ := exists_subset_card_eq (s := Jᶜ) (n := k - s) (by rwa [card_compl, Fintype.card_fin])
  have dj : Disjoint A B := disjoint_of_subset_left hA (disjoint_of_subset_right hB disjoint_compl_right)
  have eI : (A ∪ B) ∩ J = A := by
    rw [union_inter_distrib_right, inter_eq_left.2 hA, disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hB disjoint_compl_left), union_empty]
  have cE : #(A ∪ B) = k := by rw [card_union_of_disjoint dj, cA, cB]; omega
  have hn : A ∪ B ∉ wins k (fun i => if i ∈ J then -c else d) := by
    rw [hw]; unfold fam; rw [mem_filter, eI, cA, mem_range]; exact fun h => lt_irrefl _ h.2
  have lose : ∑ i ∈ A ∪ B, (if i ∈ J then -c else d) < 0 := by
    by_contra h
    exact hn (mem_filter.2 ⟨mem_powersetCard_univ.2 cE, not_lt.1 h⟩)
  rw [sm, eI, cA, cE] at lose
  rw [sm, univ_inter, card_univ, Fintype.card_fin] at h0
  have jn : #J ≤ n := by simpa using card_le_univ J
  have jr : (#J : ℝ) ≤ n := by exact_mod_cast jn
  have sk : (s : ℝ) ≤ k := by exact_mod_cast hsk
  have key : (#J * k : ℝ) < n * s := by
    by_contra hh
    have hh := not_lt.1 hh
    have e : ((n : ℝ) - #J) * (s * -c + (k - s) * d) = c * (#J * k - n * s) := by linear_combination (k - s : ℝ) * h0
    have : 0 ≤ c * (#J * k - n * s : ℝ) := mul_nonneg hc.le (by linarith)
    rcases jr.eq_or_lt with q | q
    · rw [q, sub_self, zero_mul, add_zero] at h0
      have n0 : (n : ℝ) = 0 := by nlinarith
      have : s = 0 := by have : (#J : ℝ) = 0 := q.trans n0; have : #J = 0 := by exact_mod_cast this
                         omega
      have k0 : k = 0 := by have : n = 0 := by exact_mod_cast n0
                            omega
      rw [this, k0] at lose; simp at lose
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 q) lose]
  exact_mod_cast key

/-! ### Numbers with two values -/

lemma sum_ite_card (J E : Finset (Fin n)) (a b : ℝ) : ∑ i ∈ E, (if i ∈ J then a else b) = #(E ∩ J) * a + (#E - #(E ∩ J)) * b := by
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter, filter_notMem_eq_sdiff, ← card_sdiff_add_card_inter E J]
  push_cast; ring

/-- With `a` on `J` and equal numbers elsewhere, of total 0, the sum over a `k`-set with `t` points in `J` has the sign of `a (t n - k #J)`. -/
lemma two_values (J : Finset (Fin n)) {a b : ℝ} (h0 : ∑ i, (if i ∈ J then a else b) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    ((n : ℝ) - #J) * ∑ i ∈ E, (if i ∈ J then a else b) = a * (#(E ∩ J) * n - k * #J) := by
  rw [sum_ite_card, univ_inter, card_univ, Fintype.card_fin] at h0
  rw [sum_ite_card, hE]
  linear_combination (k - #(E ∩ J) : ℝ) * h0

lemma card_lt_of_total (hn : 1 ≤ n) (J : Finset (Fin n)) {a b : ℝ} (ha : a ≠ 0) (h0 : ∑ i, (if i ∈ J then a else b) = 0) : (0 : ℝ) < n - #J := by
  have le : #J ≤ n := by simpa using card_le_univ J
  have ne : #J ≠ n := fun h => by
    rw [sum_ite_card, univ_inter, card_univ, Fintype.card_fin, h, sub_self, zero_mul, add_zero] at h0
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact (mul_ne_zero this ha) h0
  have : (#J : ℝ) < n := by exact_mod_cast lt_of_le_of_ne le ne
  linarith

/-- Equal negative numbers on `J`, equal numbers elsewhere, total 0: a `k`-set wins exactly if its share of points in `J` is at most the average. -/
theorem wins_neg (hn : 1 ≤ n) (J : Finset (Fin n)) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then -c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    0 ≤ ∑ i ∈ E, (if i ∈ J then -c else d) ↔ #(E ∩ J) * n ≤ k * #J := by
  have m := card_lt_of_total hn J (neg_ne_zero.2 hc.ne') h0
  rw [← mul_nonneg_iff_of_pos_left m, two_values J h0 hE, show -c * (#(E ∩ J) * n - k * #J : ℝ) = c * (k * #J - #(E ∩ J) * n) by ring, mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  norm_cast

/-- The same with equal positive numbers on `J`: exactly if its share is at least the average. -/
theorem wins_pos (hn : 1 ≤ n) (J : Finset (Fin n)) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    0 ≤ ∑ i ∈ E, (if i ∈ J then c else d) ↔ k * #J ≤ #(E ∩ J) * n := by
  have m := card_lt_of_total hn J hc.ne' h0
  rw [← mul_nonneg_iff_of_pos_left m, two_values J h0 hE, mul_nonneg_iff_of_pos_left hc, sub_nonneg]
  norm_cast

/-- Five equal negative numbers, equal numbers elsewhere, total 0: at `2 n = 5 k` a `k`-set wins exactly if it has at most two of the five, and for `5 k < 2 n < 6 k` exactly
if it has at most one. -/
theorem five_neg {J : Finset (Fin n)} (hJ : #J = 5) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then -c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    (2 * n = 5 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then -c else d) ↔ #(E ∩ J) ≤ 2)) ∧
    (5 * k < 2 * n → 2 * n < 6 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then -c else d) ↔ #(E ∩ J) ≤ 1)) := by
  have n5 : 5 ≤ n := by have := card_le_univ J; simpa [hJ] using this
  have t5 : #(E ∩ J) ≤ 5 := hJ ▸ card_le_card inter_subset_right
  rw [wins_neg (by omega) J hc h0 hE, hJ]
  generalize #(E ∩ J) = t at t5
  constructor <;> intros <;> interval_cases t <;> omega

/-- Five equal positive numbers, equal numbers elsewhere, total 0: at `2 n = 5 k` a `k`-set wins exactly if it has at least two of the five, and for `4 k < 2 n < 5 k` exactly
if it has at least three. -/
theorem five_pos {J : Finset (Fin n)} (hJ : #J = 5) {c d : ℝ} (hc : 0 < c) (h0 : ∑ i, (if i ∈ J then c else d) = 0) {E : Finset (Fin n)} (hE : #E = k) :
    (2 * n = 5 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then c else d) ↔ 2 ≤ #(E ∩ J))) ∧
    (4 * k < 2 * n → 2 * n < 5 * k → (0 ≤ ∑ i ∈ E, (if i ∈ J then c else d) ↔ 3 ≤ #(E ∩ J))) := by
  have n5 : 5 ≤ n := by have := card_le_univ J; simpa [hJ] using this
  have t5 : #(E ∩ J) ≤ 5 := hJ ▸ card_le_card inter_subset_right
  rw [wins_pos (by omega) J hc h0 hE, hJ]
  generalize #(E ∩ J) = t at t5
  constructor <;> intros <;> interval_cases t <;> omega

/-! ### Total 0 is enough -/

/-- The numbers less their mean have total 0, and if the total was nonnegative, then each `k`-set that wins with them wins with the numbers themselves. -/
theorem wins_centred (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ i, (x i - (∑ j, x j) / n) = 0 ∧ (0 ≤ ∑ i, x i → wins k (fun i => x i - (∑ j, x j) / n) ⊆ wins k x) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring, fun h E hE => ?_⟩
  obtain ⟨a, b⟩ := mem_filter.1 hE
  refine mem_filter.2 ⟨a, ?_⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at b
  have : (0 : ℝ) ≤ #E * ((∑ j, x j) / n) := by positivity
  linarith

/-- The least number of nonnegative `k`-sums is the same for numbers of total 0 and for numbers of nonnegative total. -/
theorem least_total_zero (hn : 1 ≤ n) (m : ℕ) :
    IsLeast {c | ∃ x : Fin n → ℝ, ∑ i, x i = 0 ∧ #(wins k x) = c} m ↔ IsLeast {c | ∃ x : Fin n → ℝ, 0 ≤ ∑ i, x i ∧ #(wins k x) = c} m := by
  have key : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i → ∃ y : Fin n → ℝ, ∑ i, y i = 0 ∧ #(wins k y) ≤ #(wins k x) := fun x hx =>
    ⟨_, (wins_centred (k := k) hn x).1, card_le_card ((wins_centred hn x).2 hx)⟩
  constructor
  · rintro ⟨⟨x, hx, e⟩, h⟩
    refine ⟨⟨x, hx.ge, e⟩, ?_⟩
    rintro c ⟨z, hz, rfl⟩
    obtain ⟨y, hy, le⟩ := key z hz
    exact (h ⟨y, hy, rfl⟩).trans le
  · rintro ⟨⟨x, hx, e⟩, h⟩
    obtain ⟨y, hy, le⟩ := key x hx
    refine ⟨⟨y, hy, le_antisymm (le.trans e.le) (h ⟨y, hy.ge, rfl⟩)⟩, ?_⟩
    rintro c ⟨z, hz, rfl⟩
    exact h ⟨z, hz.ge, rfl⟩

/-! ### The conjecture in terms of nonnegative `k`-sums, and the mirror image -/

/-- The conjecture for `n` and `k` says: some complement of an `H_s` has the least number of nonnegative `k`-sums. -/
theorem ak_iff (hk : 1 ≤ k) (hkn : k < n) :
    AKAt n k ↔ ∃ s ∈ Icc 1 k, ∀ x : Fin n → ℝ, ∑ i, x i = 0 → #(powersetCard k (univ : Finset (Fin n)) \ famH n k s) ≤ #(wins k x) := by
  have hn : 1 ≤ n := by omega
  have c : ∀ s, #(powersetCard k (univ : Finset (Fin n)) \ famH n k s) + #(famH n k s) = n.choose k := fun s => by
    rw [card_sdiff_add_card_eq_card (by unfold famH; exact filter_subset _ _), card_powersetCard, card_univ, Fintype.card_fin]
  constructor
  · intro h
    obtain ⟨s, hs, e⟩ := exists_mem_eq_sup (Icc 1 k) ⟨1, by simp; omega⟩ fun s => #(famH n k s)
    refine ⟨s, hs, fun x hx => ?_⟩
    have := h.2 ⟨powersetCard k univ \ wins k x, sdiff_subset, not_matched hn hx fun E hE => ?_, rfl⟩
    · have a := losers_card (k := k) x
      have b := c s
      rw [e] at this
      change _ ≤ #(famH n k s) at this
      omega
    · obtain ⟨a, b⟩ := mem_sdiff.1 hE
      exact not_le.1 fun h0 => b (mem_filter.2 ⟨a, h0⟩)
  · rintro ⟨s, hs, h⟩
    exact ak_of_enough hk hn ⟨s, hs, fun x hx => by have := h x hx; have := c s; omega⟩

/-- **The mirror image**: for `n ≤ 2 k` the conjecture for `n` and `n - k` gives it for `n` and `k`. -/
theorem ak_mirror (hk : 1 ≤ k) (hkn : k < n) (h2 : n ≤ 2 * k) (h : AKAt n (n - k)) : AKAt n k := by
  obtain ⟨s, hs, H⟩ := (ak_iff (by omega) (by omega)).1 h
  refine ak_of_enough hk (by omega) (enough_mirror hk hkn h2 ⟨s, hs, fun x hx => ?_⟩)
  have := H x hx
  have c : #(powersetCard (n - k) (univ : Finset (Fin n)) \ famH n (n - k) s) + #(famH n (n - k) s) = n.choose (n - k) := by
    rw [card_sdiff_add_card_eq_card (by unfold famH; exact filter_subset _ _), card_powersetCard, card_univ, Fintype.card_fin]
  omega

end AK
