/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.Arithmetic
public import OAI.NumberTheory.RankCircuits.Cash.L.NSA
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic

/-- `xrtrop` with tally-preprocessing of inputs and target. -/
scoped syntax (name := tallyXRTrop) &"tally_xrtrop"
  (ppSpace &"only")? (" [" term,* "]")? : tactic

namespace Engine.Pre

@[tactic tallyXRTrop]
def evalXRTrop : Tactic
  | `(tactic| tally_xrtrop $[only%$o]? $[[$args,*]]?) =>
    withMainContext do
      let g ← getMainGoal
      let k ← elabField (← `(NSA.Hy Real))
      let solver : Solver := fun goal input =>
        withNewMCtxDepth <| Tropic.X.proveMeta NSA.XRTrop.hook {} false goal (some k) input
      finish g solver {} (args.map (·.getElems) |>.getD #[]) o.isNone
  | _ => throwUnsupportedSyntax

end Engine.Pre
end OAI.NumberTheory.RankCircuits.Tally
