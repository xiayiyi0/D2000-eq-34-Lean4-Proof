import Lean
import Init.Grind.CommRing.Int
import Lean.Data.RArray

namespace Domino32.Ring

open Lean Meta Elab Tactic

private structure ReifyState where
  vars : Array Expr := #[]
  deriving Inhabited

private abbrev ReifyM := StateT ReifyState MetaM

private def getVar (e : Expr) : ReifyM Nat := do
  let st ← get
  for i in [:st.vars.size] do
    if ← isDefEq st.vars[i]! e then
      return i
  let idx := st.vars.size
  set { st with vars := st.vars.push e }
  return idx

private partial def reifyExpr (ty : Expr) (e : Expr) : ReifyM Expr := do
  let e := (← instantiateMVars e).headBeta
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b =>
    let ra ← reifyExpr ty a
    let rb ← reifyExpr ty b
    return mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.add) ra rb
  | HSub.hSub _ _ _ _ a b =>
    let ra ← reifyExpr ty a
    let rb ← reifyExpr ty b
    return mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.sub) ra rb
  | HMul.hMul _ _ _ _ a b =>
    let ra ← reifyExpr ty a
    let rb ← reifyExpr ty b
    return mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.mul) ra rb
  | Neg.neg _ _ a =>
    let ra ← reifyExpr ty a
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.neg) ra
  | HPow.hPow _ _ _ _ a k =>
    if let some n ← getNatValue? k then
      let ra ← reifyExpr ty a
      return mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.pow) ra (mkNatLit n)
    else
      let idx ← getVar e
      return mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (mkNatLit idx)
  | OfNat.ofNat _ n _ =>
    if let some k := n.rawNatLit? then
      return mkApp (mkConst ``Lean.Grind.CommRing.Expr.num) (toExpr (Int.ofNat k))
    else
      let idx ← getVar e
      return mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (mkNatLit idx)
  | Nat.cast _ _ n =>
    if let some k ← getNatValue? n then
      return mkApp (mkConst ``Lean.Grind.CommRing.Expr.num) (toExpr (Int.ofNat k))
    else
      let idx ← getVar e
      return mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (mkNatLit idx)
  | _ =>
    if let some k ← getIntValue? e then
      return mkApp (mkConst ``Lean.Grind.CommRing.Expr.num) (toExpr k)
    let idx ← getVar e
    return mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (mkNatLit idx)

private partial def buildRArrayGo (u : Level) (ty : Expr) (arr : Array Expr) (lo hi : Nat) : Expr :=
  if lo + 1 >= hi then
    mkApp2 (mkConst ``Lean.RArray.leaf [u]) ty arr[lo]!
  else
    let mid := (lo + hi) / 2
    let l := buildRArrayGo u ty arr lo mid
    let r := buildRArrayGo u ty arr mid hi
    mkApp4 (mkConst ``Lean.RArray.branch [u]) ty (mkNatLit mid) l r

private def buildRArray (ty : Expr) (vars : Array Expr) : MetaM Expr := do
  let u ← getDecLevel ty
  let zero ← mkAppOptM ``OfNat.ofNat #[some ty, some (mkNatLit 0), none]
  let arr := if vars.isEmpty then #[zero] else vars
  return buildRArrayGo u ty arr 0 arr.size

elab "domino_ring" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let target ← instantiateMVars target
  let target := target.consumeMData
  let some (ty, lhs, rhs) := target.eq? | throwError "domino_ring: goal is not an equality"
  let u ← getDecLevel ty
  let crInst ← synthInstance (mkApp (mkConst ``Lean.Grind.CommRing [u]) ty)
  let ((rlhs, rrhs), st) ← (do
    let a ← reifyExpr ty lhs
    let b ← reifyExpr ty rhs
    return (a, b)).run {}
  let ctx ← buildRArray ty st.vars
  let hEq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let proof := mkApp6 (mkConst ``Lean.Grind.CommRing.Expr.eq_of_toPoly_eq [u]) ty crInst ctx rlhs rrhs hEq
  goal.assign proof

instance : Lean.Grind.CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_zero := Int.add_zero
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  zero_mul := Int.zero_mul
  sub_eq_add_neg _ _ := Int.sub_eq_add_neg
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ _ := rfl
  ofNat_eq_natCast _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg _ := rfl

example (a b c : Int) : (a+b+c)^2 = a*a+b*b+c*c+2*(a*b+a*c+b*c) := by domino_ring

end Domino32.Ring
