/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Mat
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.NoiseSupport

/-!
# The perturbation for frames: a clipped Gaussian matrix
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Perturb

open scoped MatMeasure

variable {n : ℕ}

private def raw (n : ℕ) (x : Flat (n^16)) : Mat (n^16) :=
  ((n : ℝ)^13)⁻¹ • pack x

/-- The perturbation, as a function of a Gaussian vector. -/
public def noise (n : ℕ) (x : Flat (n^16)) : Mat (n^16) :=
  affine (if cost (raw n x) ≤ 1 then raw n x else 0)

@[local fun_prop] private theorem pleasant_raw : Pleasant (raw n) := by
  unfold raw; fun_prop

@[fun_prop] public theorem pleasant_noise : Pleasant (noise n) := by
  have h := (pleasant_cost.comp (pleasant_raw (n := n))).measurable
  exact pleasant_affine.comp (Pleasant.ite (measurableSet_le h measurable_const)
    pleasant_raw (Pleasant.const _))

public theorem noise_support (x : Flat (n^16)) :
    (noise n x - 1).PosSemidef ∧ ‖noise n x‖^2 ≤ 16 * ((n^16 : ℕ) : ℝ) := by
  apply support_affine
  split
  · assumption
  · simp [cost]

private theorem tail (hn : 0 < n) :
    avg (gauss (Flat (n^16))) (fun x ↦ cost (raw n x)) ≤
      2 * fourth / (n : ℝ)^4 := by
  simp only [raw,cost_smul,avg_const_mul]
  refine (mul_le_mul_of_nonneg_left avg_cost_pack (by positivity)).trans ?_
  apply le_of_eq
  rw [Nat.cast_pow]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem clip_error (hn : 0 < n) {f : Mat (n^16) → ℝ} (hf : Pleasant f)
    {M : ℝ} (hb : ∀ A, |f A| ≤ M) :
    |avg (gauss (Flat (n^16))) (fun x ↦ f (noise n x)) -
      avg (gauss (Flat (n^16))) (fun x ↦ f (affine (raw n x)))| ≤
      2*M * (2 * fourth / (n : ℝ)^4) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  rw [← avg_sub]
  refine (abs_avg_le (by fun_prop)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (tail hn) (by positivity)))
  rw [← avg_const_mul]
  refine avg_mono (by fun_prop) (by fun_prop) ?_
  intro x
  unfold noise
  split
  · rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (cost_nonneg _)
  · rename_i h
    refine (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) (le_of_not_ge h)

private theorem shift_raw (hn : 0 < n) {f : Mat (n^16) → ℝ} (hf : Pleasant f)
    {M : ℝ} (hb : ∀ A, |f A| ≤ M) {H : Mat (n^16)} (hs : H.IsSymm)
    (hH : ‖H‖ ≤ 1/(n : ℝ)^14) :
    |avg (gauss (Flat (n^16))) (fun x ↦ f (affine (raw n x) + H)) -
      avg (gauss (Flat (n^16))) (fun x ↦ f (affine (raw n x)))| ≤
      4 * (1/(n : ℝ)) * M := by
  let u : Flat (n^16) := fun i ↦ ((n : ℝ)^13 • H) i.1 i.2
  have hu : pack u = (n : ℝ)^13 • H := by ext; rfl
  have hn' : 0 < (n : ℝ) := by positivity
  have hus : Real.sqrt (u ⬝ᵥ u) ≤ 1/(n : ℝ) := by
    have : u ⬝ᵥ u = ‖pack u‖^2 := by
      rw [dotProduct,Fintype.sum_prod_type,mat_norm_sq]
      simp only [sq]; rfl
    rw [this, Real.sqrt_sq (norm_nonneg _), hu, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans (le_of_eq ?_)
    field_simp
  have he (x) : affine (raw n x) + H = affine (raw n (x + u)) := by
    have : raw n (x+u) = raw n x + H := by
      rw [raw,map_add,smul_add,hu,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
      rfl
    rw [this, affine, affine, Matrix.transpose_add, hs.eq]
    module
  simp only [he]
  exact avg_shift_pi (f := fun x ↦ f (affine (raw n x))) (by fun_prop)
    (fun _ ↦ hb _) hus (by rw [div_le_one hn']; exact_mod_cast hn)

/-- Size of the shift error of the perturbation. -/
@[expose] public def noiseShift (n : ℕ) : ℝ := 4 * (1/(n : ℝ)) + 4 * (2 * fourth / (n : ℝ)^4)

public theorem noiseShift_nn : 0 ≤ noiseShift n := by
  have := fourth_nonneg
  unfold noiseShift
  positivity

public theorem tendsto_noiseShift :
    Tendsto (fun n : ℕ ↦ 4 * (1/(n : ℝ)) + 4 * (2 * fourth / (n : ℝ)^4)) atTop (𝓝 0) := by
  convert (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4 |>.add
    ((tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (α := ℝ) (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop)
      (a := 2 * fourth)).const_mul 4) using 1
  all_goals norm_num

/-- Small symmetric shifts barely change averages over the perturbation. -/
public theorem noise_shift (hn : 0 < n) {H : Mat (n^16)} (hs : H.IsSymm)
    (hH : ‖H‖ ≤ 1/(n : ℝ)^14) {f : Mat (n^16) → ℝ} {M : ℝ} (hf : Continuous f)
    (hb : ∀ A, |f A| ≤ M) :
    |avg (gauss (Flat (n^16))) (fun x ↦ f (noise n x + H)) -
      avg (gauss (Flat (n^16))) (fun x ↦ f (noise n x))| ≤ noiseShift n * M := by
  have hp : Pleasant f :=
    Pleasant.mono_continuous (Pleasant.const M) hf (fun A ↦ by simpa using hb A)
  have h₁ := clip_error hn hp hb
  have h₂ := clip_error hn (f := fun A ↦ f (A+H)) (by fun_prop)
    (M := M) (fun A ↦ hb _)
  have h₃ := shift_raw hn hp hb hs hH
  rw [abs_le] at h₁ h₂ h₃ ⊢
  unfold noiseShift
  constructor <;> linarith

end OAI.NumberTheory.BSD.RADCOM.Frames.Perturb
