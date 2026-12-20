/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Spacing
public import OAI.NumberTheory.EllipticRank.Inv.Palette
public import OAI.NumberTheory.EllipticRank.Housing.MCash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

open Lean.Parser.Tactic

theorem _root_.OAI.NumberTheory.EllipticRank.Inv.Scale.chain (s : Scale) :
    1000000 ≤ (s.J : ℝ) ∧ (s.J : ℝ) ≤ s.l ∧ (s.l : ℝ) ^ 32 ≤ s.L ∧ s.L ^ 32 ≤ s.G ∧
    (s.G : ℝ) ^ 64 ≤ s.M ∧ (s.M : ℝ) ^ 1000000 ≤ s.T ∧ (s.T : ℝ) ^ 1000000 ≤ s.F ∧
    (s.F : ℝ) ^ 1000000 ≤ s.R ∧ (s.R : ℝ) ^ 1000000 ≤ s.H := by
  have h := s.grain
  simp only [Grains.Grain, Grains.Gaps, pow_one] at h
  obtain ⟨a, b, c, d, e, f, g, i, j, -⟩ := h
  exact ⟨by exact_mod_cast a, b, c, d, e, f, g, i, j⟩

/-- `pay [h,...]` is shorthand for `mcash only [P.s.chain,h,...]`,
unfolding `dust`, `fee`, `slack` and `disc`. Not gathering facts
from ambient locals unless `pay * ...`. The local variable `P` must be
named literally. -/
syntax (name := tacticPay) &"pay" optConfig (" *")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

macro_rules
  | `(tactic| pay $_c:optConfig $[*%$a]? $[[$hs,*]]? $[unfold [$us,*]]?) => do
    let ds := #[``Scale.dust, ``Scale.fee, ``Scale.slack, ``Scale.disc].map Lean.mkIdent
    let unfoldings := ds ++ (us.map (·.getElems)).getD #[]
    let p := Lean.mkIdent `P
    let hs := #[← `(Scale.chain (Palette.s $p))] ++ (hs.map (·.getElems)).getD #[]
    if a.isSome then
      `(tactic| mcash [$hs,*] unfold [$unfoldings,*])
    else
      `(tactic| mcash only [$hs,*] unfold [$unfoldings,*])

end OAI.NumberTheory.EllipticRank.Inv.Palette
