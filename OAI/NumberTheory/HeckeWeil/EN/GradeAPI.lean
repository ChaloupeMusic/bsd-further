/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Ops

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Operations on **emitters** (`Em`), including that tensor, grading,
and additive isomorphisms are compatible with the same operations on states. -/
class LatticeResults (G : Geo s) : Prop where
  -- Tensor
  val_box [EmAPI] [ProjLaw G] {A B} (x : Em G A) (y : Em G B) :
    (x ⊞ₑ y).val = x.val ⊗ₑ y.val
  box_le_box [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    x ⊞ₑ z ≤ y ⊞ₑ w ↔ x ≤ y ∧ z ≤ w
  box_inf [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    (x ⊞ₑ z) ⊓ (y ⊞ₑ w) = (x ⊓ y) ⊞ₑ (z ⊓ w)
  box_sup [EmAPI] [ProjLaw G] {A B} (x y : Em G A) (z w : Em G B) :
    (x ⊞ₑ z) ⊔ (y ⊞ₑ w) = (x ⊔ y) ⊞ₑ (z ⊔ w)

  -- Additive isomorphism
  val_act [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x : Em G A) :
    (g.act x).val = g.gate.act x.val
  act_le [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x y : Em G A) :
    g.act x ≤ g.act y ↔ x ≤ y
  act_inf [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x y : Em G A) :
    g.act (x ⊓ y) = g.act x ⊓ g.act y
  act_sup [EmAPI] [ProjLaw G] {A B} (g : RIso A B) (x y : Em G A) :
    g.act (x ⊔ y) = g.act x ⊔ g.act y

  val_port [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    x.port.val = (grade x.val).1
  val_ker [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    x.ker.val = (grade x.val).2
  port_inf [EmAPI] [ProjLaw G] {A B} (x y : Em G (A ×ₑ B)) :
    (x ⊓ y).port = x.port ⊓ y.port
  ker_sup [EmAPI] [ProjLaw G] {A B} (x y : Em G (A ×ₑ B)) :
    (x ⊔ y).ker = x.ker ⊔ y.ker
  port_emit [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    Emit x.val (fun _ z => z.1) x.port.val
  ker_emit [EmAPI] [ProjLaw G] {A B} (x : Em G (A ×ₑ B)) :
    Emit x.ker.val (fun _ z => (0, z)) x.val
  tag_inf [EmAPI] [ProjLaw G] {A B} {a b : ℝ} {x : Em G (A ×ₑ B)}
      (h : a ≤ b) (hx : InCap a b x) :
    x ⊓ (anchor b ⊞ₑ anchor a) = x.port ⊞ₑ anchor a
  grade_sort [EmAPI] [ProjLaw G] {A} (x y : Em G A) :
    grade ((Gate.difference (Value.id _)).act (x.val ⊗ₑ y.val)) =
      ((x ⊓ y).val, (x ⊔ y).val)

  emit_sup_iff [EmAPI] [ProjLaw G] {A B} (x : G A) (f : Value A B) (y z : Em G B) :
    Emit x f (y ⊔ z).val ↔ Emit x f y.val ∧ Emit x f z.val
  disp_sup [EmAPI] [ProjLaw G] {A B} (x : G A) (f : Value A B) (y z : Em G B) :
    disp x f (y ⊔ z).val ≤ disp x f y.val + disp x f z.val
  sort [EmAPI] [ProjLaw G] {A} {x y : G A} (h : Emit x (Value.id _) y)
      {v w : Em G A} (hvw : v ≤ w) :
    dist x w.val ^ 2 + dist y v.val ^ 2 ≤ dist x v.val ^ 2 + dist y w.val ^ 2
  fresh [EmAPI] [ProjLaw G] {A} {x : G A} {y : Em G A}
      (h : Emit x (Value.id _) y.val) (hy : 0 ≤ y) :
    size y ^ 2 + dist x y.val ^ 2 ≤ size x ^ 2

namespace Em
export LatticeResults (
  val_box box_le_box box_inf box_sup val_port val_ker port_inf ker_sup port_emit ker_emit tag_inf)
end Em

namespace RIso
export LatticeResults (
  val_act act_le act_inf act_sup)
end RIso

export LatticeResults (
  grade_sort emit_sup_iff disp_sup)

namespace Emit
export LatticeResults (
  sort fresh)
end Emit

attribute [simp]
  LatticeResults.val_box LatticeResults.box_le_box LatticeResults.box_inf LatticeResults.box_sup
  LatticeResults.val_act LatticeResults.act_le LatticeResults.act_inf LatticeResults.act_sup
  LatticeResults.val_port LatticeResults.val_ker

class GradeAPI : Prop extends EmAPI where
  lattice_inst {s : Scale} (G : Geo s) : LatticeResults G

attribute [instance] GradeAPI.lattice_inst

end OAI.NumberTheory.HeckeWeil.Ent
