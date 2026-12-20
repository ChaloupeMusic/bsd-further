/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pi
public import OAI.NumberTheory.RankCircuits.Flags.Batch
public import OAI.NumberTheory.RankCircuits.Flags.Reads
public import OAI.NumberTheory.RankCircuits.Flags.Iso

/-!
# Assembling flag coordinates
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open HX.Obj
variable (V W : (C.views g).Obj) (I : NSA.Obj.{0}) [G.Small I]

structure Loom where
  iso : (Πₕ _ : I, V.carrier) ≃ₕ W.carrier
  unit : W.unit = G.res (hcard I) * V.unit

variable {V W I}

namespace Loom
variable (D : V.Loom W I)

def raw (x : I → V.carrier.Flag) (lx : Legal x := by legal) : W.carrier.Flag :=
  D.iso.move (Flag.pi x (by legal) lx)

@[legal] theorem legal_raw : Legal (@raw G g κ C V W I _ D) := by unfold raw; legal

theorem within_raw {x : I → V.carrier.Flag} {a b} (h : ∀ i, (x i).Within a b)
    (lx : Legal x := by legal) : (D.raw x lx).Within a b :=
  (Flag.within_pi h).move _

variable [HFinite I] [Nonempty I]

include D in
theorem reads_sum (f : I → G.R) (p : I → g.R) (h : ∀ i, V.Reads (f i) (p i))
    (l : Legal f := by legal) :
    W.Reads (Scale.sum f) (ravg p) := by
  let b i := V.rel (f i)
  have lb : Legal b := by legal
  have e : W.rel (Scale.sum f) = ravg b := by
    rw [Chart.rel,D.unit,ravg,rexpect_unif lb]
    simp only [b,Chart.rel,div_eq_inv_mul]
    rw [Scale.sum_mul.{0} _ l]
    ring
  rw [reads_iff,e]
  obtain ⟨a,k⟩ := lb.approxRes
  have j (i : I) : a i =ₐ[g.v] (p i).val := by
    have e : g.Tiny ((b i).val - (p i).val) := V.reads_iff.mp (h i)
    rtrop [k i,V.le]
  rtrop [V.le,reval_approx (HDist.measure (HDist.unif I)) (by legal) k,
    reval_approx (HDist.measure (HDist.unif I)) (by legal) j]

variable [g.Small I]

def Relation (p : (V.batch I).Pt) (q : W.Pt) : Prop :=
  ∃ x : I → V.carrier.Flag, ∃ l : Legal x,
    (∀ i, V.Projects (x i) (p.atIdx i)) ∧ W.Projects (D.raw x l) q

theorem select {J : Probe} (p : J → (V.batch I).Pt) (l : Plot p) :
    ∃ q, Plot q ∧ ∀ j, D.Relation (p j) (q j) := by
  obtain ⟨a,n,b⟩ := Pt.bounded (by legal) l.asLegal
  let t := max 0 a.val
  have et : g.Mod t ∧ 0 ≤ t ∧ g.res t = a := by unfold t; rtrop
  obtain ⟨x,lx,h⟩ := select2 (J := fun _ : J => I) (by legal)
    (fun j i y => V.Projects y ((p j).atIdx i) ∧ y.box t) (by
      intro K _ j lj i li
      obtain ⟨x,lx,bx,fx,e⟩ := projects_box (r:=fun _ => t)
        (p := fun k => (p (j k)).atIdx (i k)) (fun _ => by rtrop) (fun _ => by rtrop)
        (fun k => by rw [show g.res t = a by rtrop]; exact (Pt.batch_box_iff ..).mp (b _) _)
        (by legal)
      exact ⟨x,lx,fun k => ⟨⟨fx k,congrFun e.symm k⟩,bx k⟩⟩)
  have hx := plot_iff_legal.mpr lx
  have fit (j : J) : (D.raw (x j) (hx.legal j)).Fits g :=
    ⟨_,et.1, D.within_raw (fun i => (h j i).2) _⟩
  exact ⟨fun j => W.project _ (fit j),by legal,
    fun j => ⟨_,_,fun i => (h j i).1,W.projects_project ..⟩⟩

theorem total (p) : ∃ q, D.Relation p q := by
  obtain ⟨q,_,h⟩ := D.select (J :=
    ⟨fixed PUnit,by exact ⟨by standardize; infer_instance,0,by standardize; simp⟩⟩) (fun _ => p) (by legal)
  exact ⟨_,h (std .unit)⟩

def map (p) := (D.total p).choose

variable {D} {p p' : (V.batch I).Pt} {q q' : W.Pt}

namespace Relation

end Relation

variable (D)

end Loom
end OAI.NumberTheory.RankCircuits.Arena.Obj
