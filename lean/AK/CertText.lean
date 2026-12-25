import KSums.TreeText
import AK.Find
import Lean.Meta.ReduceEval

/-!
# Short texts for tables and search trees

The certificate of a box holds only what cannot be computed quickly again: the table as differences between its rows, and of the search tree the kind of
each node. The elaborators here compute the numbers of the table and of the tree (`Tr`) from the text. They need no proof: the kernel sees their result only,
and checks it as if it had been written out.
-/

namespace AK

open Lean Elab Term Meta KSums

/-! ### Tables -/

/-- Numbers in base 30 with the lowest digit first, the last digit below 60; the characters begin at `#` and leave out the backslash. -/
def readNum (s : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut i := i; let mut n := 0; let mut b := 1
  repeat
    let c := s.get! i; let v := c.toNat - (if c.toNat > 92 then 36 else 35)
    i := i + 1
    if v < 60 then return (n + v * b, i)
    n := n + (v - 60) * b; b := b * 30
  return (n, i)

/-- A row of 16-bit fields as one number. -/
def packRow (r : Array Nat) : Nat := Id.run do
  let mut o := 0
  let m := (r.size + 63) / 64
  for j in [0:m] do
    let q := m - 1 - j; let mut x := 0
    for t in [0:64] do x := x <<< 16 ||| r.getD (64 * q + 63 - t) 0
    o := o <<< 1024 ||| x
  return o

/-- `h` rows of `n` entries: the first by its increments, each later one by what it has more than the one before; a 0 is followed by the number of further 0s. -/
def readRows (s : String) (h n : Nat) : Array Nat := Id.run do
  let b := s.toUTF8; let mut i := 0; let mut row := Array.replicate n 0; let mut out := #[]; let mut z := 0
  for k in [0:h] do
    let mut a := 0
    for j in [0:n] do
      let mut v := 0
      if z > 0 then z := z - 1
      else
        let (x, i') := readNum b i
        i := i'; v := x
        if x = 0 then
          let (y, i') := readNum b i
          i := i'; z := y
      if k = 0 then a := a + v; row := row.set! j a
      else row := row.set! j (row[j]! + v)
    out := out.push (packRow row)
  return out

/-- `rows% h n "..."`: the list of the rows. -/
elab "rows% " h:num n:num s:str : term => do
  let nat := Lean.mkConst ``Nat
  return (readRows s.getString h.getNat n.getNat).foldr (fun x l => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) nat (mkRawNatLit x) l) (mkApp (Lean.mkConst ``List.nil [Level.zero]) nat)

/-! ### Trees -/

abbrev W3 := Bool × Nat × Nat

/-- The constants of the box: rows `h`, ends of the bias, side of `2/5`. -/
structure Env where
  h : Array Nat
  p₁ : Nat
  p₂ : Nat
  m : Nat

/-- A node: variables of a tie problem, weights, bounds of the rest. -/
structure St where
  ys : List W3
  ws : List W3
  T₁ : Nat
  T₂ : Nat
  c : Nat

/-- As `KSums.norm`. -/
def normM (s : St) : St :=
  let (ws, x) := s.ws.foldr (fun (g, lo, hi) (l, x) => let x := min x hi; ((g, lo, x) :: l, x)) ([], SS)
  let (ws, _) := ws.foldl (fun (l, y) (g, lo, hi) => let y := max y lo; ((g, y, hi) :: l, y)) ([], 0)
  { s with ws := ws.reverse, c := min s.c x }

def cutM (l : List W3) (i : Nat) : List W3 × List W3 :=
  match l[i]? with
  | some (g, lo, hi) => let x := (lo + hi) / 2; (l.set i (g, lo, x), l.set i (g, x, hi))
  | none => (l, l)

/-- The root rounded up. -/
def sqrtUp (n : Nat) : Nat := let r := Nat.sqrt n; if r * r < n then r + 1 else r

/-- A reciprocal with a mantissa of 16 bits. -/
def recM (t : Nat) (up : Bool) : Nat :=
  let v := if up then (SS * SS + t - 1) / t else SS * SS / t
  let e := (if v = 0 then 0 else Nat.log2 v + 1) - 16
  let m := v >>> e
  (if up && m <<< e != v then m + 1 else m) <<< e

/-- Row and reciprocals of a table leaf. -/
def parM (E : Env) (s : St) : List Nat := Id.run do
  let c2 := min (s.c * s.c) (s.T₂ * SS); let R := s.T₁ * (SS * SS * SS)
  let mut lo := 0; let mut hi := E.h.size - 1
  if c2 = 0 then lo := hi
  for _ in [0:20] do
    if lo < hi then
      let m := (lo + hi + 1) / 2; let x := E.h[m]!
      if c2 * (SS * SS + x * x) ≤ R then lo := m else hi := m - 1
  let tl := Nat.sqrt (s.T₁ * SS)
  return [lo, recM (max (sqrtUp (s.T₂ * SS)) 1) false, if tl = 0 then 0 else recM tl true]

/-- As `zoneI`; the root, if the condition holds. -/
def zoneM (p₁ p₂ θ lam s w w' : Nat) : Option Nat :=
  let b₁ := p₁ * SS / (SS - p₁); let b₂ := p₂ * SS / (SS - p₂) + 1; let m := b₁ * θ / SS - lam
  let B := if SS ≤ 2 * b₁ then b₁ * (SS - b₁) / SS + 1 else SS / 4
  let ρ := w * SS / w' + 1; let X := p₂ * (SS - p₂) * s / (SS * SS) + 1; let t := θ * θ / SS; let u := X * SS / (X + t) + 1; let mm := m * m / SS
  let r := sqrtUp (ρ * SS)
  if 0 < mm && (SS + (B / 2 + 1)) * ρ * u + (b₂ * (SS + b₂) / (2 * SS) + 1) * r * SS + SS * SS ≤ mm * SS / (mm + (s * B / SS + 1)) * (SS * SS) then some r else none

/-- The zone leaf: the first kind and the least `lam` that will do. -/
def zoneL (E : Env) (s : St) : Option (List Nat) := Id.run do
  for i in [0:4] do
    if (i = 1 && E.m != 0) || (i = 2 && E.m != 2) then continue
    let j := kdJ i; let g := kdS i
    let n := (s.ws.filter (·.1 == g)).length
    if n < j then continue
    let mut k := n - j; let mut J := #[]; let mut o := s.T₂ * SS
    for (g', lo, hi) in s.ws do
      if g' == g && k = 0 then J := J.push (lo, hi)
      else
        o := o + hi * hi
        if g' == g then k := k - 1
    let H := J.foldl (fun a w => a + w.1) 0
    if H = 0 then continue
    let σ := o * SS / (H * H) + 1
    let mut θ := SS; let mut ok := true; let mut L : Array (Nat × Nat) := #[]; let mut w := 0
    for A in [0:2 ^ j] do
      let mut a := 0; let mut b := 0; let mut c := 0
      for t in [0:j] do
        let (lo, hi) := J[t]!
        if A >>> t % 2 = 1 then a := a + (if g then lo else hi); c := c + 1 else b := b + (if g then hi else lo)
      let dn := a * SS / (a + b); let up := (a * SS + (a + b) - 1) / (a + b)
      if kdW i c then
        w := w + E.p₂ ^ c * (SS - E.p₁) ^ (j - c)
        let (x, y) := if g then (dn, E.p₂) else (E.p₁, up)
        if x ≤ y then ok := false else θ := min θ (x - y)
      else L := L.push (if g then E.p₂ - dn else up - E.p₁, c)
    if !ok then continue
    L := L.qsort fun x y => x.1 < y.1 || (x.1 = y.1 && x.2 < y.2)
    let mut w' := 0
    for q in [0:L.size] do
      let (lam, c) := L[q]!
      w' := w' + E.p₁ ^ c * (SS - E.p₂) ^ (j - c)
      if q + 1 < L.size && L[q + 1]!.1 = lam then continue
      if let some r := zoneM E.p₁ E.p₂ θ lam σ w w' then return some [i, lam, θ, r]
  return none

def leafE (k : Nat) (l : List Nat) : Expr := mkAppN (Lean.mkConst ``Tr.leaf) ((k :: l).toArray.map mkRawNatLit)

/-- The tree of a node from its text: `t`, `0`-`9`, `A`-`Z` halve the squares of the rest, a weight, a variable; `r`, `s`, `u` reveal a weight whose cap falls by
`.15`, `.25` or `.08`; `m`, `f`, `z` are leaves (mean, rule of five, zone), `q`, `p` with a number and `;` a tie problem and a node proved elsewhere; `x` a case that does not occur;
`l` with five numbers a leaf written out. The state passed on is the position in the text. -/
partial def treeM (E : Env) (b : ByteArray) (s : St) : StateT Nat (Except String) Expr := do
  let i ← get
  if h : i < b.size then
    let c := b[i].toNat; set (i + 1)
    let num : StateT Nat (Except String) Nat := do
      let mut n := 0; let mut i ← get
      while i < b.size && b.get! i ≥ 48 && b.get! i ≤ 57 do n := 10 * n + (b.get! i).toNat - 48; i := i + 1
      set (i + 1); return n
    if c = 116 then -- t
      let x := (s.T₁ + s.T₂) / 2
      return mkApp2 (Lean.mkConst ``Tr.halfT) (← treeM E b { s with T₂ := x }) (← treeM E b { s with T₁ := x })
    if 65 ≤ c && c ≤ 90 then
      let (u, v) := cutM s.ys (c - 65)
      return mkApp3 (Lean.mkConst ``Tr.halfY) (mkRawNatLit (c - 65)) (← treeM E b { s with ys := u }) (← treeM E b { s with ys := v })
    if c = 120 then return leafE 0 [0, 0, 0, 0]
    let s := normM s
    if 48 ≤ c && c ≤ 57 then
      let (u, v) := cutM s.ws (c - 48)
      return mkApp3 (Lean.mkConst ``Tr.half) (mkRawNatLit (c - 48)) (← treeM E b { s with ws := u }) (← treeM E b { s with ws := v })
    match c with
    | 109 => return leafE 1 (0 :: parM E s)
    | 102 => return leafE 2 (0 :: parM E s)
    | 113 => let k ← num; return leafE 0 (k :: parM E s)
    | 112 => let k ← num; return leafE 3 [k, 0, 0, 0]
    | 122 => match zoneL E s with
      | some l => return leafE 4 l
      | none => throw s!"zone leaf at {i}"
    | 108 => let a ← num; let b' ← num; let c' ← num; let d ← num; let e ← num; return leafE a [b', c', d, e]
    | 114 | 115 | 117 =>
      let r := s.T₂ * SS
      let v := if s.ys.isEmpty then min s.c (Nat.sqrt r + 1) else min s.c (sqrtUp r)
      let v₂ := v - (if c = 114 then v * 3 / 20 else if c = 115 then v / 4 else v * 2 / 25)
      let T₁ := s.T₁ - (v * v / SS + 1); let T₂ := s.T₂ - v₂ * v₂ / SS
      let a ← treeM E b { s with ws := (true, v₂, v) :: s.ws, T₁, T₂, c := v }
      let d ← treeM E b { s with ws := (false, v₂, v) :: s.ws, T₁, T₂, c := v }
      let e ← treeM E b { s with c := v₂ }
      return mkApp5 (Lean.mkConst ``Tr.rev) (mkRawNatLit v) (mkRawNatLit v₂) a d e
    | _ => throw s!"character {c} at {i}"
  else throw "end of text"

/-- The numbers of a box and of a node, for the elaborator. -/
def boxNums (C : SB) (nd : Nd) : List (List Nat) :=
  [C.h, [C.p₁, C.p₂, C.m], [nd.T₁, nd.T₂, nd.c]] ++ nd.ws.map fun w => [if w.s then 1 else 0, w.lo, w.hi]

/-- The numbers as a value, by reduction. -/
def evalNums (e : Expr) : TermElabM (List (List Nat)) := Meta.withTransparency .all (Meta.reduceEval e)

def runTree (E : Env) (s : St) (t : String) : TermElabM Expr :=
  match (treeM E t.toUTF8 s).run 0 with
  | .ok (e, i) => if i = t.utf8ByteSize then return e else throwError "text left at {i}"
  | .error m => throwError m

/-- `srch% sc nd "..."`: the tree of the node `nd` of the box `sc`. -/
elab "srch% " sc:term:max nd:term:max s:str : term => do
  let e ← elabTermAndSynthesize (← `(boxNums $sc $nd)) none
  match ← evalNums e with
  | h :: [p₁, p₂, m] :: [T₁, T₂, c] :: ws =>
    runTree ⟨h.toArray, p₁, p₂, m⟩ ⟨[], ws.map fun w => (w[0]! = 1, w[1]!, w[2]!), T₁, T₂, c⟩ s.getString
  | _ => throwError "numbers"

/-- `tieT% sc d i "..."`: the tree of a tie problem in `d` variables: the cube (`i = 0`), or the face where variable `b` is `-1` (`i = 2 b + 1`) or `1` (`i = 2 b + 2`). -/
elab "tieT% " sc:term:max d:num i:num s:str : term => do
  let e ← elabTermAndSynthesize (← `(boxNums $sc ⟨[], 0, 0, 0⟩)) none
  match ← evalNums e with
  | h :: [p₁, p₂, m] :: _ =>
    let d := d.getNat; let i := i.getNat
    let st : St := if i = 0 then ⟨List.replicate d (true, 0, 16 * SS), [], SS, SS, SS⟩ else
      let x := if i % 2 = 1 then 7 * SS else 9 * SS
      ⟨(List.replicate d (true, 7 * SS, 9 * SS)).set ((i - 1) / 2) (true, x, x), [], 0, SS / 64, SS / 8⟩
    runTree ⟨h.toArray, p₁, p₂, m⟩ st s.getString
  | _ => throwError "numbers"

end AK
