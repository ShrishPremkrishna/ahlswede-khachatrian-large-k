import AK.Cube

/-!
# Disjoint pairs from two small families

`S` is a uniform `a`-subset of `Ω` and `T` a uniform `b`-subset of the rest. Put `S` and `T` inside a pair of disjoint random sets `B`, `C` whose
points are chosen independently with a probability `t < 1/2` above `a / N` and `b / N`. With probability at least 1/2 both are large
enough, and then `S`, `T` can be drawn from them. So `AK/Cube.lean` gives a bound without any error term (`small_sets`), and the pair hits
two families of small density with probability of lower order than the density (`small_gap`).
-/

set_option linter.unusedSectionVars false

namespace AK

open Finset KSums

section
variable {ι : Type*} [DecidableEq ι] {Ω : Finset ι}

/-! ### Two ways to choose a chain -/

lemma flag_sub {a m : ℕ} (h : a ≤ m) (H : Finset ι → Finset ι → ℝ) :
    lmean Ω m (fun B => lmean B a fun S => H S (B \ S)) = lmean Ω a fun S => lmean (Ω \ S) (m - a) fun R => H S R := by
  have e : ∑ B ∈ powersetCard m Ω, ∑ S ∈ powersetCard a B, H S (B \ S) = ∑ S ∈ powersetCard a Ω, ∑ R ∈ powersetCard (m - a) (Ω \ S), H S R := by
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨B, S⟩ hx
      simp only [mem_sigma, mem_powersetCard] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      exact ⟨⟨h3.trans h1, h4⟩, sdiff_subset_sdiff h1 le_rfl, by rw [card_sdiff_of_subset h3, h2, h4]⟩
    · rintro ⟨S, R⟩ hx
      simp only [mem_sigma, mem_powersetCard, subset_sdiff] at hx ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h5⟩, h4⟩ := hx
      exact ⟨⟨union_subset h1 h3, by rw [card_union_of_disjoint h5.symm, h2, h4]; omega⟩, subset_union_left, h2⟩
    · rintro ⟨B, S⟩ hx
      simp only [mem_sigma, mem_powersetCard] at hx
      simp [union_sdiff_of_subset hx.2.1]
    · rintro ⟨S, R⟩ hx
      simp only [mem_sigma, mem_powersetCard, subset_sdiff] at hx
      simp [union_sdiff_cancel_left hx.2.1.2.symm]
    · intro x _; rfl
  have l : lmean Ω m (fun B => lmean B a fun S => H S (B \ S)) = (∑ B ∈ powersetCard m Ω, ∑ S ∈ powersetCard a B, H S (B \ S)) / (m.choose a) / (#Ω).choose m := by
    rw [lmean]; congr 1; rw [sum_div]
    exact sum_congr rfl fun B hB => by rw [lmean, (mem_powersetCard.1 hB).2]
  have r : (lmean Ω a fun S => lmean (Ω \ S) (m - a) fun R => H S R) =
      (∑ S ∈ powersetCard a Ω, ∑ R ∈ powersetCard (m - a) (Ω \ S), H S R) / ((#Ω - a).choose (m - a)) / (#Ω).choose a := by
    rw [lmean]; congr 1; rw [sum_div]
    exact sum_congr rfl fun S hS => by rw [lmean, card_sdiff_of_subset (mem_powersetCard.1 hS).1, (mem_powersetCard.1 hS).2]
  rw [l, r, e, div_div, div_div]; congr 1
  have := Nat.choose_mul (n := #Ω) h
  have : ((#Ω).choose m * m.choose a : ℝ) = (#Ω).choose a * (#Ω - a).choose (m - a) := by exact_mod_cast this
  linarith

lemma flag_swap {a b : ℕ} (H : Finset ι → Finset ι → ℝ) :
    lmean Ω a (fun S => lmean (Ω \ S) b fun T => H S T) = lmean Ω b fun T => lmean (Ω \ T) a fun S => H S T := by
  have e : ∑ S ∈ powersetCard a Ω, ∑ T ∈ powersetCard b (Ω \ S), H S T = ∑ T ∈ powersetCard b Ω, ∑ S ∈ powersetCard a (Ω \ T), H S T := by
    refine sum_comm' fun S T => ?_
    simp only [mem_powersetCard, subset_sdiff, disjoint_comm (a := S)]; tauto
  have l : ∀ (a b : ℕ) (H : Finset ι → Finset ι → ℝ), lmean Ω a (fun S => lmean (Ω \ S) b fun T => H S T) =
      (∑ S ∈ powersetCard a Ω, ∑ T ∈ powersetCard b (Ω \ S), H S T) / ((#Ω - a).choose b) / (#Ω).choose a := fun a b H => by
    rw [lmean]; congr 1; rw [sum_div]
    exact sum_congr rfl fun S hS => by rw [lmean, card_sdiff_of_subset (mem_powersetCard.1 hS).1, (mem_powersetCard.1 hS).2]
  rw [l, l b a fun T S => H S T, e, div_div, div_div]; congr 1
  have h1 := Nat.choose_mul (n := #Ω) (Nat.le_add_right a b)
  have h2 := Nat.choose_mul (n := #Ω) (Nat.le_add_left b a)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← Nat.choose_symm_add, h1] at h2
  have : ((#Ω).choose a * (#Ω - a).choose b : ℝ) = (#Ω).choose b * (#Ω - b).choose a := by exact_mod_cast h2
  linarith

/-- A random `b`-subset of a random `m`-subset. -/
lemma lmean_lmean {b m : ℕ} (h : b ≤ m) (hm : m ≤ #Ω) (g : Finset ι → ℝ) : lmean Ω m (fun B => lmean B b g) = lmean Ω b g := by
  rw [flag_sub h fun S _ => g S]
  refine lmean_congr fun S hS hc => lmean_const ?_ _
  rw [card_sdiff_of_subset hS, hc]; omega

lemma lmean_const' {a : ℕ} (Ω : Finset ι) (h : a ≤ #Ω) (c : ℝ) : lmean Ω a (fun _ => c) = c := lmean_const h c

/-- A random disjoint pair inside a random `m`-set and its complement. -/
lemma lmean_pair {a b m : ℕ} (h : a ≤ m) (hm : m + b ≤ #Ω) (f g : Finset ι → ℝ) :
    lmean Ω m (fun B => lmean B a f * lmean (Ω \ B) b g) = lmean Ω a fun S => f S * lmean (Ω \ S) b g := by
  have e1 : lmean Ω m (fun B => lmean B a f * lmean (Ω \ B) b g) =
      lmean Ω m fun B => lmean B a fun S => f S * lmean ((Ω \ S) \ (B \ S)) b g := by
    refine lmean_congr fun B hB _ => ?_
    rw [mul_comm, ← lmean_mul]
    refine lmean_congr fun S hS _ => ?_
    have : (Ω \ S) \ (B \ S) = Ω \ B := by
      ext x; simp only [mem_sdiff]; have := @hS x; tauto
    rw [this, mul_comm]
  rw [e1, flag_sub h fun S R => f S * lmean ((Ω \ S) \ R) b g]
  refine lmean_congr fun S hS hc => ?_
  have c : #(Ω \ S) = #Ω - a := by rw [card_sdiff_of_subset hS, hc]
  rw [lmean_mul]; congr 1
  rw [flag_swap fun _ T => g T]
  refine lmean_congr fun T hT hc' => lmean_const ?_ _
  rw [card_sdiff_of_subset hT, hc']; omega

/-! ### Layers of the random set -/

lemma me_layers (t : ℝ) (Ω : Finset ι) (F : Finset ι → ℝ) :
    me t Ω F = ∑ m ∈ range (#Ω + 1), t ^ m * (1 - t) ^ (#Ω - m) * ((#Ω).choose m * lmean Ω m F) := by
  rw [me, sum_powerset]
  refine sum_congr rfl fun m hm => ?_
  have c := choose_cast_pos (Nat.lt_succ_iff.1 (mem_range.1 hm))
  rw [lmean, mul_div_cancel₀ _ c.ne', mul_sum]
  exact sum_congr rfl fun B hB => by rw [(mem_powersetCard.1 hB).2]

/-- Families of `b`-sets lifted to larger sets. -/
noncomputable def lift (b : ℕ) (g : Finset ι → ℝ) (B : Finset ι) : ℝ := if b ≤ #B then lmean B b g else 0

/-- The sets with at least `b` points. -/
noncomputable def big (b : ℕ) (B : Finset ι) : ℝ := if b ≤ #B then 1 else 0

lemma me_lift (s : ℝ) (b : ℕ) (g : Finset ι → ℝ) : me s Ω (lift b g) = lmean Ω b g * me s Ω (big b) := by
  rw [me_layers, me_layers, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm := Nat.lt_succ_iff.1 (mem_range.1 hm)
  by_cases h : b ≤ m
  · have e1 : lmean Ω m (lift b g) = lmean Ω b g := by
      rw [← lmean_lmean h hm]; exact lmean_congr fun B _ hB => by simp [lift, hB, h]
    have e2 : lmean Ω m (big b) = 1 := by
      rw [← lmean_const hm (1 : ℝ)]; exact lmean_congr fun B _ hB => by simp [big, hB, h]
    rw [e1, e2]; ring
  · have e1 : lmean Ω m (lift b g) = 0 := by
      rw [← lmean_const hm (0 : ℝ)]; exact lmean_congr fun B _ hB => by simp [lift, hB, h]
    have e2 : lmean Ω m (big b) = 0 := by
      rw [← lmean_const hm (0 : ℝ)]; exact lmean_congr fun B _ hB => by simp [big, hB, h]
    rw [e1, e2]; ring

lemma big_card {Ω Ω' : Finset ι} (h : #Ω = #Ω') (s : ℝ) (b : ℕ) : me s Ω (big b) = me s Ω' (big b) := by
  rw [me_layers, me_layers, h]
  refine sum_congr rfl fun m hm => ?_
  have hm := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have : ∀ Ω : Finset ι, m ≤ #Ω → lmean Ω m (big b) = if b ≤ m then 1 else 0 := fun Ω hΩ => by
    rw [← lmean_const hΩ (if b ≤ m then (1 : ℝ) else 0)]; exact lmean_congr fun B _ hB => by simp [big, hB]
  rw [this Ω (h ▸ hm), this Ω' hm]

lemma big_zero {b : ℕ} (h : #Ω < b) (s : ℝ) : me s Ω (big b) = 0 := by
  rw [← me_const (t := s) (Ω := Ω) (0 : ℝ)]
  exact me_congr fun B hB => ite_eq_right (not_le.2 ((card_le_card hB).trans_lt h))

variable {t : ℝ}

/-- With `r = -t/(1-t)` the second set is a random subset of the complement of the first. -/
lemma no_disj (h1 : t < 1) (Ω : Finset ι) : ∀ (g : Finset ι → ℝ) (B : Finset ι), B ⊆ Ω → no t (-(t / (1 - t))) Ω g B = me (t / (1 - t)) (Ω \ B) g := by
  have q : 1 - t ≠ 0 := by linarith
  induction Ω using Finset.induction_on with
  | empty => intro g B hB; simp [no, me]
  | insert i Ω hi ih =>
    intro g B hB
    by_cases hB' : i ∈ B
    · obtain ⟨A, hA, rfl⟩ : ∃ A, i ∉ A ∧ insert i A = B := ⟨B.erase i, notMem_erase i B, insert_erase hB'⟩
      have hA' : A ⊆ Ω := fun x hx => (mem_insert.1 (hB (mem_insert_of_mem hx))).resolve_left fun h => hA (h ▸ hx)
      rw [no_in hi g hA', ih _ _ hA']
      have : insert i Ω \ insert i A = Ω \ A := by
        ext x; simp only [mem_sdiff, mem_insert]
        by_cases hx : x = i
        · subst hx; simp [hi]
        · simp [hx]
      rw [this]
      refine me_congr fun C _ => ?_
      have e1 : (1 - -(t / (1 - t))) * (1 - t) = 1 := by field_simp; ring
      have e2 : -(t / (1 - t)) + (1 - -(t / (1 - t))) * t = 0 := by field_simp; ring
      rw [e1, e2]; ring
    · have hA' : B ⊆ Ω := fun x hx => (mem_insert.1 (hB hx)).resolve_left fun h => hB' (h ▸ hx)
      rw [no_out hi g hA', ih _ _ hA', insert_sdiff_of_notMem _ hB', me_insert (by simp [hi]), me_add, me_mul, me_mul]
      have e1 : -(t / (1 - t)) + (1 - -(t / (1 - t))) * (1 - t) = 1 - t / (1 - t) := by field_simp; ring
      have e2 : (1 - -(t / (1 - t))) * t = t / (1 - t) := by field_simp; ring
      rw [e1, e2]

/-- The pair of lifted families. -/
lemma me_pair (h1 : t < 1) (a b : ℕ) (f g : Finset ι → ℝ) : me t Ω (fun B => lift a f B * no t (-(t / (1 - t))) Ω (lift b g) B) =
    (lmean Ω a fun S => f S * lmean (Ω \ S) b g) * me t Ω (fun B => big a B * no t (-(t / (1 - t))) Ω (big b) B) := by
  rw [me_congr fun B hB => by rw [no_disj h1 Ω _ B hB, me_lift], me_congr (f := fun B => big a B * _) fun B hB => by rw [no_disj h1 Ω _ B hB],
    me_layers, me_layers, mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm := Nat.lt_succ_iff.1 (mem_range.1 hm)
  obtain ⟨B₀, hB₀, cB₀⟩ := exists_subset_card_eq hm
  set G := me (t / (1 - t)) (Ω \ B₀) (big b)
  have hG : ∀ B, B ⊆ Ω → #B = m → me (t / (1 - t)) (Ω \ B) (big b) = G := fun B hB hc =>
    big_card (by rw [card_sdiff_of_subset hB, card_sdiff_of_subset hB₀, hc, cB₀]) _ _
  have e1 : lmean Ω m (fun B => lift a f B * (lmean (Ω \ B) b g * me (t / (1 - t)) (Ω \ B) (big b))) =
      G * lmean Ω m (fun B => lift a f B * lmean (Ω \ B) b g) := by
    rw [← lmean_mul]; exact lmean_congr fun B hB hc => by rw [hG B hB hc]; ring
  have e2 : lmean Ω m (fun B => big a B * me (t / (1 - t)) (Ω \ B) (big b)) = G * lmean Ω m (big a) := by
    rw [← lmean_mul]; exact lmean_congr fun B hB hc => by rw [hG B hB hc]; ring
  rw [e1, e2]
  by_cases h : a ≤ m
  · by_cases h' : m + b ≤ #Ω
    · have e3 : lmean Ω m (fun B => lift a f B * lmean (Ω \ B) b g) = lmean Ω a fun S => f S * lmean (Ω \ S) b g := by
        rw [← lmean_pair h h']; exact lmean_congr fun B _ hB => by simp [lift, hB, h]
      have e4 : lmean Ω m (big a) = 1 := by
        rw [← lmean_const hm (1 : ℝ)]; exact lmean_congr fun B _ hB => by simp [big, hB, h]
      rw [e3, e4]; ring
    · have : G = 0 := big_zero (by rw [card_sdiff_of_subset hB₀, cB₀]; omega) _
      rw [this]; ring
  · have e3 : lmean Ω m (fun B => lift a f B * lmean (Ω \ B) b g) = 0 := by
      rw [← lmean_const hm (0 : ℝ)]; exact lmean_congr fun B _ hB => by simp [lift, hB, h]
    have e4 : lmean Ω m (big a) = 0 := by
      rw [← lmean_const hm (0 : ℝ)]; exact lmean_congr fun B _ hB => by simp [big, hB, h]
    rw [e3, e4]; ring

/-! ### The random sets are large enough -/

lemma me_var (t : ℝ) (Ω : Finset ι) : ∀ x : ℝ, me t Ω (fun B => (#B + x - t * #Ω) ^ 2) = x ^ 2 + t * (1 - t) * #Ω := by
  induction Ω using Finset.induction_on with
  | empty => intro x; simp [me]
  | insert i Ω hi ih =>
    intro x
    have e1 : me t Ω (fun B => ((#B : ℝ) + x - t * #(insert i Ω)) ^ 2) = (x - t) ^ 2 + t * (1 - t) * #Ω := by
      rw [← ih]; exact me_congr fun B _ => by rw [card_insert_of_notMem hi]; push_cast; ring
    have e2 : me t Ω (fun B => ((#(insert i B) : ℝ) + x - t * #(insert i Ω)) ^ 2) = (x + 1 - t) ^ 2 + t * (1 - t) * #Ω := by
      rw [← ih]; exact me_congr fun B hB => by rw [card_insert_of_notMem hi, card_insert_of_notMem fun h => hi (hB h)]; push_cast; ring
    rw [me_insert hi, e1, e2, card_insert_of_notMem hi]; push_cast; ring

/-- Chebyshev. -/
lemma few {ε : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hε : 0 < ε) (hN : 1 ≤ ε ^ 2 * #Ω) {a : ℕ} (ha : a ≤ (t - ε) * #Ω) :
    me t Ω (fun B => 1 - big a B) ≤ 1 / 4 := by
  have N0 : (0 : ℝ) ≤ #Ω := Nat.cast_nonneg _
  have N1 : (0 : ℝ) < #Ω := by rcases N0.eq_or_lt with h | h; · rw [← h] at hN; norm_num at hN
                               · exact h
  have h : me t Ω (fun B => 1 - big a B) ≤ me t Ω (fun B => 1 / (ε * #Ω) ^ 2 * (#B + 0 - t * #Ω) ^ 2) :=
    me_mono h0 h1 fun B _ => by
      unfold big; split_ifs with hB
      · simp only [sub_self]; positivity
      · have : (#B : ℝ) ≤ a := by exact_mod_cast (not_le.1 hB).le
        rw [sub_zero, one_div_mul_eq_div, one_le_div (by positivity)]
        nlinarith [mul_pos hε N1]
  refine h.trans ?_
  rw [me_mul, me_var, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right hN N0]

lemma many {ε : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) (hε : 0 < ε) (hN : 1 ≤ ε ^ 2 * #Ω) {a b : ℕ} (ha : a ≤ (t - ε) * #Ω) (hb : b ≤ (t - ε) * #Ω) :
    1 / 2 ≤ me t Ω (fun B => big a B * no t (-(t / (1 - t))) Ω (big b) B) := by
  have t1 : t ≤ 1 := by linarith
  have s0 : 0 ≤ t / (1 - t) := div_nonneg h0 (by linarith)
  have s1 : t / (1 - t) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have x := few h0 t1 hε hN ha
  have y := few h0 t1 hε hN hb
  rw [← me_no (r := -(t / (1 - t)))] at y
  have p : ∀ (a : ℕ) (B : Finset ι), 0 ≤ 1 - big a B := fun a B => by unfold big; split_ifs <;> norm_num
  have key : 1 ≤ me t Ω (fun B => big a B * no t (-(t / (1 - t))) Ω (big b) B) + me t Ω (fun B => 1 - big a B) + me t Ω (no t (-(t / (1 - t))) Ω fun B => 1 - big b B) := by
    rw [← me_add, ← me_add]
    refine (me_const (t := t) (Ω := Ω) (1 : ℝ)).ge.trans (me_mono h0 t1 fun B hB => ?_)
    rw [no_disj (by linarith) Ω _ B hB, no_disj (by linarith) Ω _ B hB]
    have e : me (t / (1 - t)) (Ω \ B) (big b) = 1 - me (t / (1 - t)) (Ω \ B) (fun B => 1 - big b B) := by
      rw [eq_sub_iff_add_eq, ← me_add]; exact (me_congr fun B _ => by ring).trans (me_const (1 : ℝ))
    have z : 0 ≤ me (t / (1 - t)) (Ω \ B) (fun B => 1 - big b B) := me_nonneg s0 s1 fun B _ => p b B
    rw [e]; nlinarith [p a B]
  linarith

lemma big_le_one (h0 : 0 ≤ t) (h1 : t ≤ 1) (a : ℕ) : me t Ω (big a) ≤ 1 := by
  rw [← me_const (t := t) (Ω := Ω) (1 : ℝ)]; exact me_mono h0 h1 fun B _ => by unfold big; split_ifs <;> norm_num

end

/-- **Disjoint pairs from two families**: a bound of higher order than the densities, for sizes up to `(t - ε) N`, `t < 1/2`. -/
theorem small_sets {t ε : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) (hε : 0 < ε) : ∃ L : ℕ, 1 ≤ L ∧ ∀ {ι : Type} [DecidableEq ι] (Ω : Finset ι) (a b : ℕ)
    (f g : Finset ι → ℝ), 1 ≤ ε ^ 2 * #Ω → a ≤ (t - ε) * #Ω → b ≤ (t - ε) * #Ω → (∀ S, 0 ≤ f S) → (∀ S, f S ≤ 1) → (∀ S, 0 ≤ g S) →
      (∀ S, g S ≤ 1) → (lmean Ω a (fun S => f S * lmean (Ω \ S) b g) / 2) ^ (2 * L) ≤ lmean Ω a f ^ L * lmean Ω b g ^ (L + 1) := by
  have t1 : t ≤ 1 := by linarith
  have q : 0 < 1 - t := by linarith
  have hr : |-(t / (1 - t))| < 1 := by rw [abs_neg, abs_of_nonneg (by positivity), div_lt_one q]; linarith
  obtain ⟨m, hm⟩ := exists_doubling h0 (by linarith) hr
  refine ⟨2 ^ (m + 1), Nat.one_le_two_pow, fun {ι} _ Ω a b f g hN ha hb hf hf' hg hg' => ?_⟩
  have L0 : ∀ (b : ℕ) (g : Finset ι → ℝ), (∀ S, 0 ≤ g S) → ∀ B, 0 ≤ lift b g B := fun b g hg B => by
    unfold lift; split_ifs
    · exact lmean_nonneg fun S _ _ => hg S
    · exact le_rfl
  have L1 : ∀ (b : ℕ) (g : Finset ι → ℝ), (∀ S, g S ≤ 1) → ∀ B, lift b g B ≤ 1 := fun b g hg B => by
    unfold lift; split_ifs with h
    · rw [← lmean_const h (1 : ℝ)]; exact lmean_mono fun S _ _ => hg S
    · exact zero_le_one
  have M : ∀ (b : ℕ) (g : Finset ι → ℝ), (∀ S, 0 ≤ g S) → 0 ≤ me t Ω (lift b g) ∧ me t Ω (lift b g) ≤ lmean Ω b g := fun b g hg => by
    refine ⟨me_nonneg h0.le t1 fun B _ => L0 b g hg B, ?_⟩
    rw [me_lift]
    exact mul_le_of_le_one_right (lmean_nonneg fun S _ _ => hg S) (big_le_one h0.le t1 b)
  have c := corr h0 (by linarith) (Ω := Ω) hm (L0 a f hf) (L1 a f hf') (L0 b g hg) (L1 b g hg')
  rw [me_pair (by linarith)] at c
  set P := lmean Ω a fun S => f S * lmean (Ω \ S) b g
  have P0 : 0 ≤ P := lmean_nonneg fun S _ _ => mul_nonneg (hf S) (lmean_nonneg fun T _ _ => hg T)
  have w := many h0.le h1.le hε hN ha hb
  obtain ⟨u0, u1⟩ := M a f hf
  have u2 := u0.trans u1
  obtain ⟨v0, v1⟩ := M b g hg
  calc (P / 2) ^ (2 * 2 ^ (m + 1)) ≤ (P * me t Ω (fun B => big a B * no t (-(t / (1 - t))) Ω (big b) B)) ^ (2 * 2 ^ (m + 1)) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) _
    _ ≤ _ := c
    _ ≤ _ := by gcongr

/-- **The gap**: if a pair hits both families with probability at least `h` times the density of the first, and the density of the
second is at most `C` times that of the first, then the first density is 0 or at least a constant. -/
theorem small_gap {t ε h C : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) (hε : 0 < ε) (hh : 0 < h) (hC : 0 < C) : ∃ η > 0, ∀ {ι : Type} [DecidableEq ι]
    (Ω : Finset ι) (a b : ℕ) (f g : Finset ι → ℝ), 1 ≤ ε ^ 2 * #Ω → a ≤ (t - ε) * #Ω → b ≤ (t - ε) * #Ω → (∀ S, 0 ≤ f S) → (∀ S, f S ≤ 1) →
      (∀ S, 0 ≤ g S) → (∀ S, g S ≤ 1) → h * lmean Ω a f ≤ lmean Ω a (fun S => f S * lmean (Ω \ S) b g) → lmean Ω b g ≤ C * lmean Ω a f →
        lmean Ω a f < η → lmean Ω a f = 0 := by
  obtain ⟨L, hL, H⟩ := small_sets h0 h1 hε
  refine ⟨(h / 2) ^ (2 * L) / C ^ (L + 1), by positivity, fun {ι} _ Ω a b f g hN ha hb hf hf' hg hg' h2 h3 h4 => ?_⟩
  have c := H Ω a b f g hN ha hb hf hf' hg hg'
  set u := lmean Ω a f
  have u0 : 0 ≤ u := lmean_nonneg fun S _ _ => hf S
  have v0 : 0 ≤ lmean Ω b g := lmean_nonneg fun S _ _ => hg S
  by_contra hne
  have up : 0 < u := lt_of_le_of_ne u0 (Ne.symm hne)
  have e : (h / 2) ^ (2 * L) * u ^ (2 * L) ≤ C ^ (L + 1) * u * u ^ (2 * L) := by
    calc _ = (h * u / 2) ^ (2 * L) := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := c
      _ ≤ u ^ L * (C * u) ^ (L + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have := le_of_mul_le_mul_right e (by positivity)
  rw [lt_div_iff₀ (by positivity)] at h4
  linarith

end AK
