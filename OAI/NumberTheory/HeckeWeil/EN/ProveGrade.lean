/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.LargeHeat
public import OAI.NumberTheory.HeckeWeil.EN.BuildEm
public import OAI.NumberTheory.HeckeWeil.EN.GradeAPI

/-!
# Discharge of GradeAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale}

lemma lattice (G : Geo s) : LatticeResults G where
  val_box := ENProof.val_box
  box_le_box := ENProof.box_le_box
  box_inf := ENProof.box_inf
  box_sup := ENProof.box_sup
  val_act := ENProof.val_act
  act_le := ENProof.act_le
  act_inf := ENProof.act_inf
  act_sup := ENProof.act_sup
  val_port := ENProof.val_port
  val_ker := ENProof.val_ker
  port_inf := ENProof.port_inf
  ker_sup := ENProof.ker_sup
  port_emit := ENProof.port_emit
  ker_emit := ENProof.ker_emit
  tag_inf := ENProof.tag_inf
  grade_sort := ENProof.grade_sort
  emit_sup_iff := ENProof.emit_sup_iff
  disp_sup := ENProof.disp_sup
  sort := ENProof.sort
  fresh := ENProof.fresh

/-- Grading, entropy, emitter operations. Includes `EmAPI`. -/
theorem gradeAPI : GradeAPI where
  toEmAPI := emAPI
  lattice_inst := lattice

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
