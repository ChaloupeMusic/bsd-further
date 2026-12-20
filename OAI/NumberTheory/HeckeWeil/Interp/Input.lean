/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Interp.Geo

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR Real Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

variable (S : System K)

/-- Rectangle and ramp values, indexed by v, interval, width, depth/top. -/
structure Jets (A : Geo K) where
  jet : (v : PrimeOne K) → Band → ℝ → ℝ → A.Y v
  ramp : (v : PrimeOne K) → Band → ℝ → ℝ → A.Y v

/-- Cut compatibility with lower and upper intervals -/
structure Rect {X : Type*} [ShiftLat X] (J : ℝ → X) (r : ℝ) : Prop where
  cap {t} (ht : 0 ≤ t) : InCap 0 t (J t)
  lower {s t} (hs : 0 ≤ s) (hst : s ≤ t) : J t ⊓ anchor s = J s
  upper {s t} (hs : 0 ≤ s) (hst : s ≤ t) : J t ⊔ anchor s = shift (J (t - s)) s

/-- Strict window over an interval and width (not necessarily a period). -/
structure Full (D : ℝ) (v : PrimeOne K) (I : Band) (w : ℝ) : Prop where
  len : I.len ≤ S.L
  pos : 0 < w

variable {A : Geo K}

structure Local (D : ℝ) (J : Jets A) : Prop where
  rect {v I w} : Full S D v I w → Rect (J.jet v I w) (w * I.len)
  generation {v I w T} : Full S D v I w → 0 ≤ T →
    IsLUB ((fun z => J.jet v I (w * (1 - z)) (T * z)) '' Set.Ico 0 1) (J.ramp v I w T)

def CallBound (J : Jets A) (s : Finset (PrimeOne K)) (I : Band) (w T err : ℝ) : Prop :=
  let c := ∑ v ∈ s, ponWt K v
  let z := fun v => J.ramp v I w (T / c)
  let P := hn (aug (ponWt K) A.R A.h s z 0)
  ∀ t : ℝ, 0 ≤ t → t ≤ T →
    (∑ v ∈ s, ponWt K v * call 0 (z v) (t / c)) ≤ call 0 P t + err

def Selection (s : Finset (PrimeOne K)) (C R D : ℝ) (J : Jets A) : Prop :=
  ∀ (slide : Bool) (I : Band) (w : ℝ), I.len = S.L → 0 < w →
    D / w ≤ R ^ (1 / C) →
    (∀ v ∈ s, 2 * w * log v.p ≤ ambient K D) →
    ∃ I' : Band, ∃ w' : ℝ, I'.len = S.L ∧
      (if slide then I'.u ∈ Set.Icc I.u (1.2 * I.u) ∧ w' = w
       else I' = I ∧ w' ∈ Set.Icc w (1.2 * w)) ∧
      CallBound J s I' w' (R * w * I.u)
        (D * w' * I'.mass + I'.u * w' ^ 2 * (log R) ^ C)

end OAI.NumberTheory.HeckeWeil.Interp
