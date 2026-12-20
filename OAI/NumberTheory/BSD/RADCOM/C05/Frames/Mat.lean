/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrices for frames
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames
public section

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

variable {m : ℕ}

theorem mat_norm_sq (H : Mat m) : ‖H‖ ^ 2 = ∑ i, ∑ j, H i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

theorem mat_one_sq : ‖(1 : Mat m)‖ ^ 2 = (m : ℝ) := by
  rw [mat_norm_sq]
  simp [Matrix.one_apply]

theorem mat_vec_sq (u v : Half m) :
    ‖Matrix.vecMulVec u v‖ ^ 2 = (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [mat_norm_sq, dotProduct, dotProduct, Finset.sum_mul]
  simp only [Matrix.vecMulVec_apply, mul_pow, Finset.mul_sum]
  simp only [sq]

namespace MatMeasure

scoped instance : MeasurableSpace (Mat m) := borel _

scoped instance : BorelSpace (Mat m) := ⟨rfl⟩

end MatMeasure

end
end OAI.NumberTheory.BSD.RADCOM.Frames
