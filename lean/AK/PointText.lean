import AK.Point
import AK.CertText

/-! # The outcomes of a problem at `2/5`, written as text: `n` a node, `v x` a number, `f a,b,c` a form; prefix order -/

namespace AK

open Lean Elab Term Meta

def readBz (s : String) : Except String Expr := do
  let int := Lean.mkConst ``Int
  let mut st : Array Expr := #[]
  let mut last : String := ""
  for t in (s.splitOn " ").reverse do
    match t with
    | "n" =>
      let some a := st.back? | throw "outcomes"
      let some b := st.pop.back? | throw "outcomes"
      st := st.pop.pop.push (mkApp2 (Lean.mkConst ``Bz.nd) a b)
    | "v" =>
      let some n := last.toNat? | throw "outcomes"
      st := st.push (mkApp (Lean.mkConst ``Bz.val) (mkRawNatLit n))
    | "f" =>
      let mut l := mkApp (Lean.mkConst ``List.nil [Level.zero]) int
      for c in (last.splitOn ",").reverse do
        let some i := c.toInt? | throw "form"
        let e := match i with
          | .ofNat n => mkApp (Lean.mkConst ``Int.ofNat) (mkRawNatLit n)
          | .negSucc n => mkApp (Lean.mkConst ``Int.negSucc) (mkRawNatLit n)
        l := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) int e l
      st := st.push (mkApp (Lean.mkConst ``Bz.act) l)
    | _ => last := t
  match st.toList with
  | [e] => return e
  | _ => throw "not one problem"

elab "bz% " s:str : term => do
  match readBz s.getString with
  | .ok e => return e
  | .error m => throwError m

end AK
