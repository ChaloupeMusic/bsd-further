/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Rates
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Pull
import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Measured
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank

/-!
# Rank completeness of restrictions

Cuts in a restriction object are balanced cuts of the diagram.
These are determined by their vertex cuts in generic fibers. For
a Cauchy sequence of cuts, each vertex cut converges. The vertex degrees
have a uniform lower bound (by proportionality 'SD'), so the generic
cuts in the limit are still rational; on tapes they still have
nonnegative degree, hence neutrality. Thus the limit family of cuts
gives a balanced cut, proving completeness.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Sheet.Table OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Here] {P : GoodSet}

namespace RRack
variable (r : W.RRack P)

abbrev generic (i : SlotV) := W.η.comp (r.pt i)

local instance length : r.cat.Length := (generic r (.tape 1)).pullLength

local instance lp : (generic r (.tape 1)).LengthPreserving :=
  (generic r (.tape 1)).pullLength_lengthPreserving

lemma rho (X : r.cat.Ob) : (r.table X).ρ = X.rk :=
  (generic r (.tape 1)).rk_ob (Sheet.Map.Total.all X)

local instance ranked : r.cat.Ranked :=
  Ranked.ofPos fun X h => by
    rw [← rho]
    refine lt_of_le_of_ne (ρ_nonneg _) (Ne.symm fun e => ?_)
    have : X = 0 := r.table_injective (by
      rw [r.table_zero]
      exact (r.property X).ρ_eq_zero_iff.mp e)
    exact h (by simp [this])

public def pack :
    W.RPack P where
  rack := r
  rho := r.rho

end RRack
end OAI.NumberTheory.BSD.RADCOM.Coh
