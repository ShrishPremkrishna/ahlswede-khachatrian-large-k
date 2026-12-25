import KSums.Tie

/-!
# The search below three blocks: the checker

The tree, the means and the linear forms are those of `KSums/Search.lean` and `KSums/Tie.lean`. New are
* `lookF`: past the last column of the table the bound `1 - 1 / (4 z ^ 2 + 1)` for an offset of at least `z` norms;
* the zone leaf: some weights of one sign outweigh the others, in integers for all biases of the box;
* the rule of five: for `p ≤ 2/5` at least three of the ten pairs of five positive weights have offset `≥ 0`, whatever the other weights are;
* ties at the single bias `p = 2/5`, where the linear forms need to agree only for this `p`.
There is no star zone and no triple zone.
-/

namespace AK

open KSums

noncomputable section

/-- The data of a box: table, biases, target over `2 ^ 16`, and the side of `2/5`: `0` for `p < 2/5`, `1` for `p = 2/5`, `2` for `p > 2/5`. -/
structure SB where
  g : Grid
  p₁ : ℕ
  p₂ : ℕ
  h : List ℕ
  W : List ℕ
  T : ℕ
  m : ℕ

/-- The bound for an offset of at least `z` norms, from `z ^ 2`. -/
def farV (z : ℕ) : ℕ := Nat.sub 65536 (Nat.div (Nat.add 65536 (Nat.mul 4 z)) (Nat.add (Nat.mul 4 z) 1))

/-- As `look`, with `farV` past the last column. -/
def lookF (g : Grid) (w r₂ r₁ P M : ℕ) : ℕ :=
  bif Nat.ble M P then frc (Nat.add g.I₀ (Nat.shiftRight (Nat.mul (Nat.mul (Nat.sub P M) r₂) g.G) 120)) fun i => bif Nat.ble i g.I₁ then fldB w i
    else frc (fldB w g.I₁) fun v => frc (Nat.div (Nat.sub i g.I₀) g.G) fun z => frc (farV (Nat.mul z z)) fun u => bif Nat.ble v u then u else v
  else bif Nat.beq r₁ 0 then 0 else
    frc (Nat.shiftRight (Nat.add (Nat.mul (Nat.mul (Nat.sub M P) r₁) g.G) (Nat.pred (Nat.pow 2 120))) 120) fun d => bif Nat.ble d g.I₀ then fldB w (Nat.sub g.I₀ d) else 0

/-! ### Ties -/

/-- A problem with `d` variables, `y = u · weights / D`. -/
structure PB where
  d : ℕ
  b : Bs
  D : ℕ
  u : List (List ℤ)

/-- The form `g - p s` is `D` times the form `x - p s'`: identically, or for `p = 2/5`. -/
def idOK (m D : ℕ) (g s x s' : List ℤ) : Bool :=
  bif Nat.beq m 1 then eqP (axpy 5 g (axpy (-2) s [])) (axpy (5 * D) x (axpy (-2 * D) s' []))
  else eqP g (axpy D x []) && eqP s (axpy D s' [])

/-- As `KSums.ent`. -/
def entB (L : ℕ → ℕ → ℕ) (m D p₁ p₂ q₁ q₂ : ℕ) (u : List (List ℤ)) (b : Bs) : List WI → List ℤ → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Bs.rec (motive := fun _ => List WI → List ℤ → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun v ws _ _ P M P' M' => List.rec (motive := fun _ => Bool) (Nat.ble v (ev L p₁ p₂ q₁ q₂ [] P M P' M')) (fun _ _ _ => false) ws)
    (fun f ws x s _ _ _ _ => List.rec (motive := fun _ => Bool) (Nat.beq f.length u.length && idOK m D (comb Co.g f u) (comb Co.sg f u) x s) (fun _ _ _ => false) ws)
    (fun _ _ l r ws x s P M P' M' => List.rec (motive := fun _ => Bool) false (fun w ws _ => Bool.rec (motive := fun _ => Bool)
      ((frc (Nat.add P (Nat.mul p₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul p₂ w.lo)) fun P' => l ws (0 :: x) (1 :: s) P M P' M') &&
        frc (Nat.add M (Nat.mul q₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul q₂ w.hi)) fun M' => r ws (1 :: x) (1 :: s) P M P' M')
      ((frc (Nat.add M (Nat.mul p₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul p₂ w.hi)) fun M' => l ws (0 :: x) (1 :: s) P M P' M') &&
        frc (Nat.add P (Nat.mul q₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul q₂ w.lo)) fun P' => r ws (1 :: x) (1 :: s) P M P' M') w.s) ws) b

/-- The problem is won if the mean is above the target. -/
def PB.win (K : PB) (T : ℕ) (m : ℕ → ℕ → ℕ) (X : List Co → ℕ) : Bool := Nat.blt T (K.b.V m X 0)

/-- A leaf of a tie problem: 0 enters the inner problem `i` of the list `Ks`, 1 is the mean. -/
def PB.leaf (K : PB) (C : SB) (Ks : List PB) (q₁ q₂ : ℕ) : LeafF := fun k i j r₂ r₁ ys ws T₁ T₂ c =>
  parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w =>
    Nat.rec (motive := fun _ => Bool)
      (pick Ks i fun K' => Nat.beq K'.u.length K'.d && Nat.blt 0 K'.D &&
        entK (fun b' x s => entB (lookF C.g w r₂ r₁) C.m K'.D C.p₁ C.p₂ q₁ q₂ K'.u b' ws x s) (fun f k => dotB C.p₁ C.p₂ q₁ q₂ k f ys 0 0 0 0) K.b K'.b [])
      (fun _ _ => K.win C.T (mixi C.p₁ C.p₂ q₁ q₂) (fun f => dotV C.p₁ C.p₂ q₁ q₂ (ev (lookF C.g w r₂ r₁) C.p₁ C.p₂ q₁ q₂ ws) f ys 0 0 0 0)) k

/-- Continue with the constants of `C` evaluated. -/
def SB.eval (C : SB) (k : SB → ℕ → ℕ → Bool) : Bool :=
  frc C.g.G fun G => frc C.g.I₀ fun I₀ => frc C.g.I₁ fun I₁ => frc C.p₁ fun p₁ => frc C.p₂ fun p₂ => frc C.T fun T => frc C.m fun m =>
    frc (Nat.sub SS p₁) fun q₁ => frc (Nat.sub SS p₂) fun q₂ => k ⟨⟨G, I₀, I₁⟩, p₁, p₂, C.h, C.W, T, m⟩ q₁ q₂

/-- The whole problem, given the inner problems `Ks`: as `KSums.Prob.run`. -/
def PB.run (K : PB) (C : SB) (Ks : List PB) (a : Tr) (fs : List (Tr × Tr)) : Bool := C.eval fun C q₁ q₂ =>
  frc (fld (nth C.W 0) C.g.I₀) fun w => K.win C.T (mixi C.p₁ C.p₂ q₁ q₂) (fun _ => w) &&
    a.ok (K.leaf C Ks q₁ q₂) (cube K.d) [] SS SS SS && allBelow K.d fun b => pick fs b fun f =>
      f.1.ok (K.leaf C Ks q₁ q₂) (face false K.d b) [] 0 (Nat.div SS 64) (Nat.div SS 8) &&
      f.2.ok (K.leaf C Ks q₁ q₂) (face true K.d b) [] 0 (Nat.div SS 64) (Nat.div SS 8)

/-! ### Zones -/

/-- The weights of sign `s` but for the first (smallest) `d` of them, and all others. -/
def takeS (s : Bool) : List WI → ℕ → List WI × List WI
  | [], _ => ([], [])
  | w :: ws, d => bif w.s == s then
      Nat.rec (motive := fun _ => List WI × List WI) (w :: (takeS s ws 0).1, (takeS s ws 0).2) (fun d _ => ((takeS s ws d).1, w :: (takeS s ws d).2)) d
    else ((takeS s ws d).1, w :: (takeS s ws d).2)

/-- How many weights have the sign `s`. -/
def cntS (s : Bool) : List WI → ℕ
  | [] => 0
  | w :: ws => bif w.s == s then cntS s ws + 1 else cntS s ws

/-- The `j` largest weights of sign `s`, and all others. -/
def topS (s : Bool) (j : ℕ) (ws : List WI) : List WI × List WI := takeS s ws (cntS s ws - j)

/-- The sum of `f` over the patterns of a list of pairs: the first numbers of the chosen pairs, the second numbers of the others, and the size are added up. -/
def sumP (f : ℕ → ℕ → ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], a, b, c => f a b c
  | w :: l, a, b, c => sumP f l a (b + w.2) c + sumP f l (a + w.1) b (c + 1)

/-- The kinds: `0` two of three, `1` at most one of five, `2` three of five, `3` neither of two. Size, sign, and winning numbers. -/
def kdJ (i : ℕ) : ℕ := match i with | 0 => 3 | 1 => 5 | 2 => 5 | _ => 2
@[inherit_doc kdJ] def kdS (i : ℕ) : Bool := match i with | 0 => true | 1 => false | 2 => true | _ => false
@[inherit_doc kdJ] def kdW (i c : ℕ) : Bool := match i with | 0 => Nat.ble 2 c | 1 => Nat.ble c 1 | 2 => Nat.ble 3 c | _ => Nat.beq c 0

/-- Kind `1` is used only below `2/5`, kind `2` only above. -/
def kdOK (m i : ℕ) : Bool := match i with | 0 => true | 1 => Nat.beq m 0 | 2 => Nat.beq m 2 | 3 => true | _ => false

/-- The offset of a pattern is at least `θ` times the sum of sizes: `a` bounds the sizes in the pattern, `b` the others. -/
def thOK (s : Bool) (p₁ p₂ θ a b : ℕ) : Bool :=
  bif s then Nat.ble ((θ + p₂) * (a + b)) (a * SS) else Nat.ble (a * SS + θ * (a + b)) (p₁ * (a + b))

/-- The offset of a pattern is at least `- lam` times the sum of sizes. -/
def laOK (s : Bool) (p₁ p₂ lam a b : ℕ) : Bool :=
  bif s then Nat.ble (p₂ * (a + b)) (a * SS + lam * (a + b)) else Nat.ble (a * SS) ((p₁ + lam) * (a + b))

/-- The condition of the zone lemma, everything over `SS`; `r` is an upper bound for the root of `w / w'`. -/
def zoneI (p₁ p₂ θ lam s w w' r : ℕ) : Bool :=
  frc (p₁ * SS / (SS - p₁)) fun b₁ => frc (p₂ * SS / (SS - p₂) + 1) fun b₂ => frc (b₁ * θ / SS - lam) fun m => frc (bif Nat.ble SS (2 * b₁) then b₁ * (SS - b₁) / SS + 1 else SS / 4) fun B =>
  frc (w * SS / w' + 1) fun ρ => frc (p₂ * (SS - p₂) * s / (SS * SS) + 1) fun X => frc (θ * θ / SS) fun t => frc (X * SS / (X + t) + 1) fun u => frc (m * m / SS) fun mm =>
    Nat.blt 0 m && Nat.blt 0 w' && Nat.ble (2 * p₂) SS && Nat.ble (ρ * SS) (r * r) && Nat.blt 0 mm &&
      Nat.ble ((SS + (B / 2 + 1)) * ρ * u + (b₂ * (SS + b₂) / (2 * SS) + 1) * r * SS + SS * SS) (mm * SS / (mm + (s * B / SS + 1)) * (SS * SS))

/-- The zone leaf: kind `i`, the constants `θ`, `lam` and the root `r`. -/
def SB.zone (C : SB) (T₂ i lam θ r : ℕ) (ws : List WI) : Bool :=
  let JU := topS (kdS i) (kdJ i) ws
  let L := JU.1.map fun w => bif kdS i then (w.lo, w.hi) else (w.hi, w.lo)
  let j := kdJ i
  frc ((JU.1.map WI.lo).sum) fun H =>
  kdOK C.m i && Nat.beq JU.1.length j && Nat.blt 0 H && Nat.blt 0 θ && (bif kdS i then Nat.ble (θ + C.p₂) SS else Nat.ble θ C.p₁) &&
  Nat.beq (sumP (fun a b c => bif kdW i c && !(thOK (kdS i) C.p₁ C.p₂ θ a b) then 1 else 0) L 0 0 0) 0 &&
  zoneI C.p₁ C.p₂ θ lam ((T₂ * SS + sqH JU.2) * SS / (H * H) + 1)
    (sumP (fun _ _ c => bif kdW i c then C.p₂ ^ c * (SS - C.p₁) ^ (j - c) else 0) L 0 0 0)
    (sumP (fun a b c => bif !(kdW i c) && laOK (kdS i) C.p₁ C.p₂ lam a b then C.p₁ ^ c * (SS - C.p₂) ^ (j - c) else 0) L 0 0 0) r

/-! ### The rule of five -/

/-- As `ev` for positive weights `J` before the weights `U`; `c` counts the successes in `J`, and outcomes with two of them count 0. -/
def ev5 (L : ℕ → ℕ → ℕ) (p₁ p₂ q₁ q₂ : ℕ) (U : List WI) : List WI → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], c, P, M, P', M' => bif Nat.beq c 2 then 0 else ev L p₁ p₂ q₁ q₂ U P M P' M'
  | w :: J, c, P, M, P', M' => mixi p₁ p₂ q₁ q₂ (frc (Nat.add M (Nat.mul p₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul p₂ w.hi)) fun M' => ev5 L p₁ p₂ q₁ q₂ U J c P M P' M')
      (frc (Nat.add P (Nat.mul q₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul q₂ w.lo)) fun P' => ev5 L p₁ p₂ q₁ q₂ U J (c + 1) P M P' M')

def SB.five (C : SB) (L : ℕ → ℕ → ℕ) (q₁ q₂ : ℕ) (ws : List WI) : Bool :=
  let JU := topS true 5 ws
  Nat.beq C.m 0 && Nat.beq JU.1.length 5 &&
    Nat.blt C.T (ev5 L C.p₁ C.p₂ q₁ q₂ JU.2 JU.1 0 0 0 0 0 + 3 * (C.p₁ * C.p₁) * (q₂ * q₂ * q₂) * fld (nth C.W 0) C.g.I₀ / (SS * SS * SS * SS * SS))

/-! ### The main search -/

/-- Not empty. -/
def neL (ws : List WI) : Bool := List.rec (motive := fun _ => Bool) false (fun _ _ _ => true) ws

/-- The leaves of the main search: 0 enters problem `i`, 1 the mean, 2 the rule of five, 3 a node of the list `N` proved elsewhere, 4 the zone of kind `i`. -/
def SB.leaf (C : SB) (N : List Nd) (Ks : List PB) (q₁ q₂ : ℕ) : LeafF := fun k i j r₂ r₁ _ ws T₁ T₂ c =>
  let L := fun (f : (ℕ → ℕ → ℕ) → Bool) => neL ws && parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w => f (lookF C.g w r₂ r₁)
  Nat.rec (motive := fun _ => Bool) (L fun L => pick Ks i fun K => Nat.beq K.u.length K.d && Nat.blt 0 K.D &&
      entB L C.m K.D C.p₁ C.p₂ q₁ q₂ K.u K.b ws [] [] 0 0 0 0) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (L fun L => Nat.blt C.T (ev L C.p₁ C.p₂ q₁ q₂ ws 0 0 0 0)) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (L fun L => C.five L q₁ q₂ ws) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (pick N i fun n => within ws n.ws && Nat.ble n.T₁ T₁ && Nat.ble T₂ n.T₂ && Nat.ble c n.c) (fun k _ =>
  Nat.rec (motive := fun _ => Bool) (C.zone T₂ i j r₂ r₁ ws) (fun _ _ => false) k) k) k) k) k

/-- The tree `a` closes the node `n`, given the nodes `N` and the problems `Ks`. -/
def SB.run (C : SB) (N : List Nd) (Ks : List PB) (a : Tr) (n : Nd) : Bool :=
  C.eval fun C q₁ q₂ => a.ok (C.leaf N Ks q₁ q₂) [] n.ws n.T₁ n.T₂ n.c

/-- The root of the search by row `j`: what is not below the two first nodes. -/
def SB.top (C : SB) (g₀ m j : ℕ) : Bool :=
  Nat.ble g₀ C.T && Nat.blt C.T (fld (nth C.W j) C.g.I₀) && Nat.ble (nth C.h j * nth C.h j) (m * (SS * SS)) && Nat.beq (nth C.h 0) 0

end

end AK
