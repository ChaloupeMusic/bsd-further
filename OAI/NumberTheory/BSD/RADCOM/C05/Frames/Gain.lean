/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Money
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Score

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open scoped Fast

/-! ## Selection -/

open MeasureTheory

theorem Line.select_avg (u : Line)
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, Zero (X n)]
    [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n))
    [∀ n, Nice (μ n)] [∀ n, IsProbabilityMeasure (μ n)]
    (f g : ∀ n, X n → ℝ)
    (hf : ∀ n, Pleasant (f n)) (hg : ∀ n, Pleasant (g n))
    (B : ℝ) (hb : ∀ n x, f n x ≤ B) (hn : ∀ n x, 0 ≤ g n x)
    (hs : 0 ≤ᵢ u.g (fun n => avg (μ n) (f n)))
    (hc : u.g (fun n => avg (μ n) (g n)) ≺ 1) :
    ∃ x : ∀ n, X n,
      u.g (fun n => avg (μ n) (f n)) ≤ᵢ u.g (fun n => f n (x n)) ∧
      u.g (fun n => g n (x n)) ≺ 1 := by
  let k (n) := (Real.sqrt (Line.tiny n + avg (μ n) (g n)))⁻¹
  have hp (n) : Pleasant (fun x => k n * g n x - f n x) := by fun_prop
  choose x hx using fun n => exists_le_avg (μ := μ n) (hp n)
  refine ⟨x, ?_⟩
  gtrop +zetaDelta u [hx, hc, hs, fun n => ann (μ n) (hn n) (hg n),
    fun n => hb n (x n), fun n => hn n (x n)] with [avg_pull]

/-! ## Expected augmented score -/

variable {κ : Bool → ℝ}

namespace Plan

variable {A : Arena κ} [A.Valid] {r m : ℕ}
  (p : Plan A r) (v : Payment)

@[fun_prop] theorem ple_cmp_aug :
    Pleasant (fun w : Col r m => (p.compress w).aug v) := by
  unfold aug score Shape.tax hatGain
  fun_prop

theorem avg_cmp_aug (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => (p.compress w).aug v) =
      p.target v - ((correction m 4 - 1) * p.Q4 +
        (∑ j ∈ Finset.range v.k, v.a j * ((correction m (2*j+2) - 1) * p.M j)) +
        signCoeff ^ 2 * (2 * (p.S / m))) := by
  unfold aug target score Shape.tax hatGain
  simp only [avg_pull, p.avg_cmp_Q4, p.avg_cmp_B hm, p.avg_cmp_D hm, p.avg_cmp_S hm,
    p.avg_cmp_M, p.avg_cmp_hatD hm, p.avg_cmp_hatS hm, p.avg_cmp_hatC hm]
  simp only [sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib]
  abel

end Plan

variable {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  {r : ℕ → ℕ} {p : Plans A r}

namespace Slow

variable {d : ℕ → Dial} (h : Slow u p d)
include h

omit [∀ n, (A n).Valid] in
theorem correction_one (j : ℕ) :
    u.g (fun n => correction (d n).m j) ≈ᵢ u.c 1 :=
  u.limit_iff.mpr ((tendsto_correction j).comp h.grow_m)

variable (v : Payment) (hi : 1 ≤ᵢ u.g (fun n => (p n).score v))
include hi

theorem avg_aug :
    u.g (fun n => avg (gauss (Col (r n) (d n).m)) (fun w => ((p n).compress w).aug v)) ≈ᵢ
      u.g (fun n => (p n).target v) := by
  have herr : u.g (fun n => ∑ j ∈ Finset.range v.k,
      v.a j * ((correction (d n).m (2*j+2) - 1) * (p n).M j)) ≺ 1 := by
    rw [Line.g_sum]
    refine Line.sum_much fun j hj => ?_
    have hm := (show High u p v.toWeights (fun _ => v.k) from hi).moment
      (.of_forall fun _ => Finset.mem_range.mp hj)
    gtrop u [hm, h.correction_one (2*j+2)]
  gtrop u [fun n => (p n).avg_cmp_aug v (d n).mp, herr, h.correction_one 4,
    h.fourth, h.S, u.infinite h.grow_m]

theorem pick :
    ∃ w : ∀ n, Col (r n) (d n).m,
      u.g (fun n => (p n).target v) ≤ᵢ u.g (fun n => ((p n).compress (w n)).aug v) ∧
      u.g (fun n => (d n).money (p n) (w n)) ≺ 1 := by
  obtain ⟨w, hw, hc⟩ := u.select_avg (fun n => gauss (Col (r n) (d n).m))
    _ _ (fun n => (p n).ple_cmp_aug v) (fun n => (d n).ple_money (p n))
    v.cap (fun _ _ => Plan.aug_cap ..) (fun n => (d n).money_nn (p n))
    (by gtrop u [h.avg_aug v hi, hi, h.target_lead v]) h.avg_money
  exact ⟨w, by gtrop u [hw, h.avg_aug v hi], hc⟩

end Slow

/-- Compression and matrix perturbation: gain in score proportional to
uncentralized energy. -/
theorem Balanced.gain (b : Balanced u p) (v : Payment)
    (hi : 1 ≤ᵢ u.g (fun n => (p n).score v)) :
    ∃ (m' : ℕ → ℕ) (p' : Plans A m'), Balanced u p' ∧
      u.g (fun n => (p n).target v) ≤ᵢ u.g (fun n => (p' n).score v) := by
  obtain ⟨d,h⟩ := b.slow
  obtain ⟨w,hw,hc⟩ := h.pick v hi
  choose h' t ht using fun n => (d n).spend (p n) u (w n) (Line.tiny_pos n)
  let q : Plans A (fun n => (d n).m) := fun n => (p n).compress (w n)
  change _ ≤ᵢ u.g (fun n => (q n).aug v) at hw
  obtain ⟨he,hs,ho,hs'⟩ :
      u.g (fun n => (q n).E) ≺ 1 ∧
      u.g (fun n => (q n).slope) ≺ 1 ∧
      u.g (fun n => (q.grade h' n).hatOff) ≺ 1 ∧
      u.g (fun n => (q.grade h' n).slope) ≺ 1 := by
    gtrop +zetaDelta u [ht, hc, fun n => (q n).E_nn, fun n => (q.grade h' n).hatOff_nn]
      with [Plans.grade]
  have bq : Balanced u q := ⟨b.sound, he, hs, by
    gtrop u [hw, b.target_lead v, hi, fun n => (q n).aug_coercive v, fun n => (q n).Q4_nn]⟩
  have b' := bq.grade h' hs'
  -- The augmented score is paid for by post-refinement score.
  refine ⟨_, _, b', hw.trans ?_⟩
  gtrop u [bq.hat_gain (fun n => (t n).some) b' ho,
    fun n => (q n).score_grade v (t n).some] with [Plan.aug]

/-- Get a high-scoring and centralized sequence, for a single payment. -/
theorem Balanced.full (b : Balanced u p) (v : Payment) (hi : 1 ≤ u.g (fun n => (p n).score v)) :
    ∃ (k : ℕ → ℕ) (q : Plans A k), Balanced u q ∧
      1 ≤ᵢ u.g (fun n => (q n).score v) ∧
      u.g (fun n => (q n).D) ≈ᵢ u.g (fun n => (q n).S) := by
  -- To maximize, allow all plans with the slope and envelope conditions.
  let X n := (l : ℕ) × Plan (A n) l
  let P (q : ∀ n, X n) :=
    u.g (fun n => (q n).2.E) ≺ 1 ∧ u.g (fun n => (q n).2.slope) ≺ 1
  have hd (a : ℕ → (∀ n, X n)) (ha : ∀ j, P (a j)) :
      ∀ᶠ k in u.diag atTop, P (fun n => a (k n) n) :=
    (u.diag_much (f := fun j n => (a j n).2.E) (.of_forall fun j => (ha j).1)).and
      (u.diag_much (f := fun j n => (a j n).2.slope) (.of_forall fun j => (ha j).2))
  let x : ∀ n, X n := fun n => ⟨r n,p n⟩
  have hx : P x := ⟨b.env, b.slope⟩
  obtain ⟨y,hy,hmax⟩ := u.maximize P hd (fun _ q => q.2.score v) v.cap
    (fun q _ => u.le fun n => (q n).2.score_cap v) ⟨x,hx,hi⟩
  let q : Plans A (fun n => (y n).1) := fun n => (y n).2
  have hq : 1 ≤ᵢ u.g (fun n => (q n).score v) := calc
    _ ≤ _ := hi
    _ ≤ᵢ _ := hmax x hx
  have hbal : Balanced u q :=
    ⟨b.sound, hy.1, hy.2, (show High u q v.toWeights (fun _ => v.k) from hq).fourth⟩
  refine ⟨_, q, hbal, hq, ?_⟩
  -- Maximality implies zero gain.
  obtain ⟨l,z,hz,hgain⟩ := hbal.gain v hq
  have hle : u.g (fun n => (q n).target v) ≤ᵢ u.g (fun n => (q n).score v) :=
    hgain.trans (hmax (fun n => ⟨l n,z n⟩) ⟨hz.env,hz.slope⟩)
  gtrop u [hle, hbal.gg_eq false, signCoeff_pos, fun n => (q n).D_le] with [Plan.target]

/-- Now we can diagonalize for all moments. -/
theorem Strong.central (h : Strong u p) :
    ∃ (m : ℕ → ℕ) (q : Plans A m), Central u q := by
  obtain ⟨w,hw⟩ := h.weights
  choose d y hy hi hf using
    fun j => h.toBalanced.full (w.take j) (hw j)
  let q (k : ℕ → ℕ) : Plans A (fun n => d (k n) n) := fun n => y (k n) n

  have hq : ∀ᶠ k in u.diag atTop, High u (q k) w k := by
    have h1 : u.g (fun _ => 1) = 1 := by simp only [g_pull]
    unfold High
    rw [← h1]
    exact u.diag_ale (g' := fun j n => (y j n).score (w.take j))
      (f := fun _ _ => 1) (.of_forall fun j => by rw [h1]; exact hi j)

  have he : ∀ᶠ k in u.diag atTop, Central u (q k) := by
    filter_upwards [hq, u.diag_self atTop,
      u.diag_much (f := fun j n => (y j n).E) (.of_forall fun j => (hy j).env),
      u.diag_much (f := fun j n => (y j n).slope) (.of_forall fun j => (hy j).slope),
      u.diag_ale (f := fun j n => (y j n).S) (g' := fun j n => (y j n).D)
        (.of_forall fun j => (hf j).symm.le)]
      with k hk ht he hs hd
    refine {
      sound := h.sound
      env := he
      slope := hs
      fourth := hk.fourth
      gap := hk.gap
      moment := fun j => hk.moment (ht.eventually_gt_atTop j)
      full := ?_
    }
    gtrop u [hd, fun n => (q k n).D_le] with [q]
  obtain ⟨k, hk⟩ := he.exists
  exact ⟨_, q k, hk⟩

end OAI.NumberTheory.BSD.RADCOM.Frames
