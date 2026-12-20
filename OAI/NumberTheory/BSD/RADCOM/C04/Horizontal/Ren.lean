/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.BlockLA
import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

/-!
# Horizontal renaming API

For injective color-preserving renamings of axes.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

variable {s t : Finset ℕ} {A B : HMat ℕ} {P Q : QMat ℕ ℕ} {f g : ℕ → ℕ}

/-- Injective and color-preserving on a set of axes. -/
structure CanRen (s : Finset ℕ) (f : ℕ → ℕ) : Prop where
  color : ∀ i ∈ s, OAI.NumberTheory.BSD.RADCOM.color (f i) = OAI.NumberTheory.BSD.RADCOM.color i
  inj : Set.InjOn f s

namespace CanRen

lemma pd (hf : CanRen s f) (ha : A.PD s) : (A.ren f).PD (s.image f) :=
  ha.ren hf.color hf.inj

lemma card (hf : CanRen s f) : (s.image f).card = s.card :=
  Finset.card_image_iff.mpr hf.inj

lemma mono (hf : CanRen s f) (h : t ⊆ s) : CanRen t f :=
  ⟨fun i hi => hf.color i (h hi), hf.inj.mono h⟩

lemma comp (hg : CanRen (s.image f) g) (hf : CanRen s f) :
    CanRen s (g ∘ f) where
  color _ hi := (hg.color _ (Finset.mem_image_of_mem _ hi)).trans (hf.color _ hi)
  inj := hg.inj.comp hf.inj (fun _ hi => Finset.mem_image_of_mem _ hi)

lemma id (s) : CanRen s id := ⟨fun _ _ => rfl, fun _ _ _ _ h => h⟩

private lemma rightInv (h : Set.LeftInvOn g f s) :
    Set.LeftInvOn f g (s.image f) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  rw [h hi]

lemma inv (hf : CanRen s f) (h : Set.LeftInvOn g f s) :
    CanRen (s.image f) g where
  color j hj := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [h hi, hf.color i hi]
  inj := (rightInv h).injOn

lemma integral (hf : CanRen s f) :
    (QMat.selectOn s f).Integral True OAI.NumberTheory.BSD.RADCOM.color OAI.NumberTheory.BSD.RADCOM.color :=
  QMat.Graded.selectOn hf.color

lemma pull_of_subset (hf : CanRen t f) (ha : A.PD s) (h : s ⊆ t) :
    CanPull A (.selectOn t f) where
  integral := hf.integral
  pd := ⟨_, s.image f, ha,
    (ha.on.mono h).ren_eq f ▸ (hf.mono h).pd ha, (hf.mono h).card.symm⟩

lemma pull (hf : CanRen s f) (ha : A.PD s) :
    CanPull A (.selectOn s f) :=
  hf.pull_of_subset ha (Finset.Subset.refl s)

lemma disjoint (hf : CanRen (s ∪ t) f) (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hi'
  have e := hf.inj (Finset.mem_union_right _ hk) (Finset.mem_union_left _ hj) he
  exact Finset.disjoint_left.mp h hj (e ▸ hk)

end CanRen

lemma CanPull.diagId (ha : A.PD s) : CanPull A (.diagId s) where
  integral := QMat.Graded.diagId s
  pd := ⟨_, s, ha, by rw [ha.on.pull_diagId]; exact ha, rfl⟩

variable (W : Coh) [W.Coords] (E : Curve)

variable [MarkerAPI]

lemma hpull_cut (ha : A.PD s) (hp : CanPull A P) :
    W.hpull E A (QMat.diagId s * P) = W.hpull E A P := by
  rw [← W.hpull_comp E (CanPull.diagId ha) (by rw [ha.on.pull_diagId]; exact hp),
    W.hpull_diagId E ha, ha.on.pull_diagId, Arr.comp_id (W.hpull_on ..).src]

open CategoryTheory AG.Space

end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.Coh

class HRenTagAPI : Prop where
  hren_axis (W : Coh) [W.Coords] (E : Curve) {i : ℕ} {f : ℕ → ℕ} {q : ℚ} :
    color (f i) = color i → 0 < q →
    W.hren E (q • HMat.diagId {i}) f = W.unaryTag i (f i) q

export HRenTagAPI (hren_axis)

end OAI.NumberTheory.BSD.RADCOM.Coh
