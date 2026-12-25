import AK.Find

/-!
# Ties at the single bias `2/5`: the checker

At `p = 2/5` the offsets of a head are rational forms in the weights, and a small set of variables expresses the nearly tied ones with coefficients such as
`1/2` or `3/2`. So the problems here have forms with integer coefficients over a common denominator `E`, without the bias. Trees, variables and leaves are as in
`KSums/Tie.lean` and `AK/Find.lean`. The main search meets a problem `PB` in the weights of the head themselves; `PZ.trans` says that a problem in fewer
variables implies it.
-/

namespace AK

open KSums

noncomputable section

/-- Outcomes as `KSums.Bs`, with integer forms. -/
inductive Bz where
  | val (v : ℕ)
  | act (f : List ℤ)
  | nd (l r : Bz)

/-- A problem with `d` variables, `y = u · weights / D`, and forms over `E`. -/
structure PZ where
  d : ℕ
  b : Bz
  D : ℕ
  E : ℕ
  u : List (List ℤ)

/-- The mean over the outcomes. -/
def Bz.V (m : ℕ → ℕ → ℕ) (X : List ℤ → ℕ) (b : Bz) : ℕ := Bz.rec (motive := fun _ => ℕ) (fun v => v) (fun f => X f) (fun _ _ l r => m l r) b

/-- A lower bound `P - M` of a form over all variables, handed on; `o` if the lengths differ. -/
def dotZ {α : Type} (k : ℕ → ℕ → α) (o : α) (f : List ℤ) : List WI → ℕ → ℕ → α :=
  List.rec (motive := fun _ => List WI → ℕ → ℕ → α) (fun ys P M => List.rec (motive := fun _ => α) (k P M) (fun _ _ _ => o) ys)
    (fun c _ ih ys P M => List.rec (motive := fun _ => α) o (fun y ys _ => Int.rec (motive := fun _ => α)
      (fun a => frc (Nat.add P (Nat.mul a y.lo)) fun P => frc (Nat.add M (Nat.mul a (8 * SS))) fun M => ih ys P M)
      (fun a => frc (Nat.add P (Nat.mul (Nat.succ a) (8 * SS))) fun P => frc (Nat.add M (Nat.mul (Nat.succ a) y.hi)) fun M => ih ys P M) c) ys) f

/-- From a sum over `E` to an offset over `SS ^ 2`. -/
def sclZ {α : Type} (E : ℕ) (k : ℕ → ℕ → α) (P M : ℕ) : α := frc (Nat.div (Nat.mul P SS) E) fun P => frc (Nat.div (Nat.add (Nat.mul M SS) (Nat.pred E)) E) fun M => k P M

/-- `∑ f u`. -/
def combZ : List ℤ → List (List ℤ) → List ℤ
  | c :: f, u :: us => axpy c u (combZ f us)
  | _, _ => []

/-- The outcomes of the weights `ws` against an inner problem. The offset so far is `x / (5 A)` as a form in the weights passed and the outer variables. -/
def entZ (L : ℕ → ℕ → ℕ) (A D E p₁ p₂ q₁ q₂ : ℕ) (u : List (List ℤ)) (b : Bz) : List WI → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Bz.rec (motive := fun _ => List WI → List ℤ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun v ws _ P M P' M' => List.rec (motive := fun _ => Bool) (Nat.ble v (ev L p₁ p₂ q₁ q₂ [] P M P' M')) (fun _ _ _ => false) ws)
    (fun f ws x _ _ _ _ => List.rec (motive := fun _ => Bool) (Nat.beq f.length u.length && eqP (axpy (5 * A) (combZ f u) []) (axpy (D * E) x [])) (fun _ _ _ => false) ws)
    (fun _ _ l r ws x P M P' M' => List.rec (motive := fun _ => Bool) false (fun w ws _ => Bool.rec (motive := fun _ => Bool)
      ((frc (Nat.add P (Nat.mul p₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul p₂ w.lo)) fun P' => l ws (-2 * A :: x) P M P' M') &&
        frc (Nat.add M (Nat.mul q₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul q₂ w.hi)) fun M' => r ws (3 * A :: x) P M P' M')
      ((frc (Nat.add M (Nat.mul p₁ w.hi)) fun M => frc (Nat.add M' (Nat.mul p₂ w.hi)) fun M' => l ws (-2 * A :: x) P M P' M') &&
        frc (Nat.add P (Nat.mul q₁ w.lo)) fun P => frc (Nat.add P' (Nat.mul q₂ w.lo)) fun P' => r ws (3 * A :: x) P M P' M') w.s) ws) b

/-- The outcomes of a problem `b` and of the weights revealed in it against an inner problem `b'`; `d` gives the lower bound of a form. -/
def entZK (e : Bz → List ℤ → ℕ → ℕ → Bool) (d : List ℤ → (ℕ → ℕ → Bool) → Bool) (b : Bz) : Bz → Bool :=
  Bz.rec (motive := fun _ => Bz → Bool)
    (fun v b' => Bz.rec (motive := fun _ => Bool) (fun v' => Nat.ble v' v) (fun _ => false) (fun _ _ _ _ => false) b')
    (fun f b' => d f (e b' (axpy 5 f [])))
    (fun _ _ l r b' => Bz.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => false) (fun l' r' _ _ => l l' && r r') b') b

/-- A leaf: 0 enters the inner problem `i`, 1 is the mean. -/
def PZ.leaf (K : PZ) (C : SB) (Ks : List PZ) (q₁ q₂ : ℕ) : LeafF := fun k i j r₂ r₁ ys ws T₁ T₂ c =>
  parOK (nth C.h j) T₁ T₂ c r₂ r₁ && frc (nth C.W j) fun w =>
    Nat.rec (motive := fun _ => Bool)
      (pick Ks i fun K' => Nat.beq K'.u.length K'.d && Nat.blt 0 K'.D && Nat.blt 0 K'.E &&
        entZK (fun b' x P M => entZ (lookF C.g w r₂ r₁) K.E K'.D K'.E C.p₁ C.p₂ q₁ q₂ K'.u b' ws x P M P M) (fun f k => dotZ (sclZ K.E k) false f ys 0 0) K.b K'.b)
      (fun _ _ => Nat.blt C.T (K.b.V (mixi C.p₁ C.p₂ q₁ q₂) fun f => dotZ (sclZ K.E fun P M => ev (lookF C.g w r₂ r₁) C.p₁ C.p₂ q₁ q₂ ws P M P M) 0 f ys 0 0)) k

/-- The whole problem, given the inner problems `Ks`. -/
def PZ.run (K : PZ) (C : SB) (Ks : List PZ) (a : Tr) (fs : List (Tr × Tr)) : Bool := C.eval fun C q₁ q₂ =>
  Nat.blt 0 K.E && frc (fld (nth C.W 0) C.g.I₀) fun w => Nat.blt C.T (K.b.V (mixi C.p₁ C.p₂ q₁ q₂) fun _ => w) &&
    a.ok (K.leaf C Ks q₁ q₂) (cube K.d) [] SS SS SS && allBelow K.d fun b => pick fs b fun f =>
      f.1.ok (K.leaf C Ks q₁ q₂) (face false K.d b) [] 0 (Nat.div SS 64) (Nat.div SS 8) &&
      f.2.ok (K.leaf C Ks q₁ q₂) (face true K.d b) [] 0 (Nat.div SS 64) (Nat.div SS 8)

/-- The outcomes of the problem `b` in the weights are those of `b'` in the variables `u`: numbers may only fall, forms agree at `p = 2/5`. -/
def trB (D E : ℕ) (u : List (List ℤ)) : Bs → Bz → Bool
  | .val v, .val v' => Nat.ble v' v
  | .act f, .act f' => eqP (axpy 5 (combZ f' u) []) (axpy (D * E) (axpy 5 (f.map Co.g) (axpy (-2) (f.map Co.sg) [])) [])
  | .nd l r, .nd l' r' => trB D E u l l' && trB D E u r r'
  | _, _ => false

/-- The problem `Z` implies the problem `K` in the weights. -/
def PZ.trans (Z : PZ) (K : PB) : Bool := Nat.beq Z.u.length Z.d && Nat.blt 0 Z.D && Nat.blt 0 Z.E && trB Z.D Z.E Z.u K.b Z.b

end

end AK
