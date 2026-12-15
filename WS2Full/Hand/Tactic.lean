module

public meta import Lean

@[expose] public section

/-!
# U2 tactic: splitting an `if` on its own decidability instance

`split` is unreliable on the `if`s produced by `simp only` here (it reports "could not split").
`hsplit_at h` / `hsplit_goal`:
1. find the first `ite` (in the type of `h`, resp. in the goal) whose condition has no loose bound
   variables and contains no `ite`,
2. split on the condition with the `if`'s own `Decidable` instance (`MVarId.byCasesDec`),
3. rewrite that `ite` by `if_pos` / `if_neg`.

Only ordinary proof terms are built (`Decidable.casesOn`, `Eq.mpr`, `if_pos`, `if_neg`); the kernel
checks them as usual, so nothing is added to the trusted base.  (Own implementation of the idea;
no declaration of `In/*` is imported.)  `hsplit` splits the first `if` of hypothesis `h0` if there is
one, else of the goal.
-/

open Lean Meta Elab Tactic

namespace WS2Full.Hand

/-- First `ite` subterm whose condition is closed under binders and contains no `ite`. -/
meta def findIte? (e : Expr) : Option Expr :=
  e.find? fun s => s.isAppOfArity ``ite 5 && !(s.getArg! 1).hasLooseBVars &&
    ((s.getArg! 1).find? (fun t => t.isAppOfArity ``ite 5)).isNone

/-- Split the first `if` of hypothesis `hName`. -/
meta def iteSplitHyp (g : MVarId) (hName : Name) : MetaM (Option (MVarId × MVarId)) := g.withContext do
  let some decl := (← getLCtx).findFromUserName? hName
    | return none
  let ty ← instantiateMVars decl.type
  let some it := findIte? ty | return none
  let α := it.getArg! 0
  let c := it.getArg! 1
  let inst := it.getArg! 2
  let t := it.getArg! 3
  let e := it.getArg! 4
  let (sPos, sNeg) ← g.byCasesDec c inst `hc
  let branch (s : ByCasesSubgoal) (thm : Name) : MetaM MVarId := s.mvarId.withContext do
    let some decl := (← getLCtx).findFromUserName? hName
      | throwError "hsplit: lost hypothesis {hName}"
    let pf ← mkAppOptM thm #[some c, some inst, some (mkFVar s.fvarId), some α, some t, some e]
    let r ← s.mvarId.rewrite (← instantiateMVars decl.type) pf
    let res ← s.mvarId.replaceLocalDecl decl.fvarId r.eNew r.eqProof
    return res.mvarId
  return some (← branch sPos ``if_pos, ← branch sNeg ``if_neg)

/-- Split the first `if` of the goal. -/
meta def iteSplitGoal (g : MVarId) : MetaM (Option (MVarId × MVarId)) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some it := findIte? ty | return none
  let α := it.getArg! 0
  let c := it.getArg! 1
  let inst := it.getArg! 2
  let t := it.getArg! 3
  let e := it.getArg! 4
  let (sPos, sNeg) ← g.byCasesDec c inst `hc
  let branch (s : ByCasesSubgoal) (thm : Name) : MetaM MVarId := s.mvarId.withContext do
    let pf ← mkAppOptM thm #[some c, some inst, some (mkFVar s.fvarId), some α, some t, some e]
    let r ← s.mvarId.rewrite (← instantiateMVars (← s.mvarId.getType)) pf
    s.mvarId.replaceTargetEq r.eNew r.eqProof
  return some (← branch sPos ``if_pos, ← branch sNeg ``if_neg)

/-- `hsplit_at h`: split the first `if` in hypothesis `h`; fails if none. -/
elab "hsplit_at " h:ident : tactic => do
  let g ← getMainGoal
  match ← iteSplitHyp g h.getId with
  | none => throwError "hsplit_at: no `if` in {h.getId}"
  | some (g1, g2) => replaceMainGoal [g1, g2]

/-- `hsplit_goal`: split the first `if` in the goal; fails if none. -/
elab "hsplit_goal" : tactic => do
  let g ← getMainGoal
  match ← iteSplitGoal g with
  | none => throwError "hsplit_goal: no `if` in the goal"
  | some (g1, g2) => replaceMainGoal [g1, g2]

end WS2Full.Hand
