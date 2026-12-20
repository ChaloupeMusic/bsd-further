/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Interp.Rect

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR

variable {K : Type} [Field K] [NumberField K] {A : Geo K}

/-- Capacity input. Choose an HN cut for the indicated references. -/
def CutProperty (A : Geo K) : Prop :=
  ∀ (s : Finset (PrimeOne K)) (z : ∀ v, A.Y v) (T : ℝ),
    0 ≤ T → (∀ v ∈ s, InCap 0 T (z v)) → ∀ t, 0 < t →
    let P := hn (aug (ponWt K) A.R A.h s z 0)
    ∃ x : A.L, A.ht x ≤
      ↑((∑ v ∈ s, ponWt K v * len (A.spec v x T ⊓ z v)) -
        t * len x - call 0 P t : ℝ)

def loss (v : PrimeOne K) (z : A.Y v) (x : A.L) (T t : ℝ) :=
  call 0 z t - len (A.spec v x T ⊓ z) + t * len x

section
variable [AngleAPI.{1, 0}] {v : PrimeOne K} (z : A.Y v) (x : A.L) {T t : ℝ}

theorem loss_eq (ht : 0 ≤ t) (hT : t ≤ T) :
    loss v z x T t = gap (A.spec v x t) z +
      gap (z ⊔ anchor t) (A.spec v x T ⊓ z ⊔ anchor t) := by
  have h := len_val (A.spec v x T ⊓ z) (anchor t)
  rw [inf_right_comm, (A.isSpec v).inf_anchor x ht hT] at h
  rw [loss, call, shift_origin, gap_eq_sup,
      gap_of_ge (sup_le_sup (inf_le_right (a := A.spec v x T) (b := z)) le_rfl),
      gap, (A.isSpec v).len _ ht]
  linarith

theorem loss_gap (ht : 0 ≤ t) (hT : t ≤ T) :
    gap (A.spec v x t) z +
      gap (z ⊔ anchor t) (A.spec v x T ⊔ anchor t) ≤ loss v z x T t := by
  rw [loss_eq z x ht hT]
  exact add_le_add le_rfl (gap_anti_right _ (sup_le_sup inf_le_left le_rfl))

theorem loss_nonneg (ht : 0 ≤ t) (hT : t ≤ T) : 0 ≤ loss v z x T t :=
  (add_nonneg (gap_nonneg ..) (gap_nonneg ..)).trans (loss_gap z x ht hT)

end

/-- Total weight. -/
def weight (s : Finset (PrimeOne K)) := ∑ v ∈ s, ponWt K v

theorem weight_pos {s : Finset (PrimeOne K)} (hs : s.Nonempty) : 0 < weight s :=
  Finset.sum_pos (fun _ _ => ponWt_pos _ _) hs

variable {J : Jets A} {S : System K} {D : ℝ} {I : Band} {w W T : ℝ} {v : PrimeOne K}

theorem Full.mono (h : Full S D v I W) (hw : 0 < w) :
    Full S D v I w :=
  ⟨h.len, hw⟩

theorem Full.profile (h : Full S D v I W) {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    Full S D v I (W * (1 - z)) :=
  h.mono (mul_pos h.pos (sub_pos.mpr hz.2))

theorem Local.gen (H : Local S D J) (h : Full S D v I W) (hT : 0 ≤ T)
    {z : ℝ} (hz : z ∈ Set.Ico 0 1) :
    J.jet v I (W * (1 - z)) (T * z) ≤ J.ramp v I W T :=
  (H.generation h hT).1 (Set.mem_image_of_mem _ hz)

theorem Local.cap_ramp (H : Local S D J) (h : Full S D v I W) (hT : 0 ≤ T) :
    InCap 0 T (J.ramp v I W T) := by
  constructor
  · have := H.gen h hT (z := 0) ⟨le_rfl, zero_lt_one⟩
    rwa [mul_zero, sub_zero, mul_one, (H.rect h).zero, ← anchor_zero] at this
  · apply (H.generation h hT).2
    rintro _ ⟨z, hz, rfl⟩
    exact ((H.rect (h.profile hz)).cap (mul_nonneg hT hz.1)).2.trans
      (anchor_mono (mul_le_of_le_one_right hT hz.2.le))

variable [AngleAPI.{1, 0}]

/-- Capacity and pressure imply a proxy controlling losses at all targets. -/
theorem CallBound.cut {s : Finset (PrimeOne K)} {err t : ℝ}
    (cb : CallBound J s I W T err) (H : Local S D J)
    (cp : CutProperty A) (hs : s.Nonempty) (full : ∀ v ∈ s, Full S D v I W)
    (ht : 0 < t) (hle : t ≤ T / weight s) :
    ∃ x : A.L, A.ht x ≤ ↑err ∧
      ∀ v ∈ s, loss v (J.ramp v I W (T / weight s)) x (T / weight s) t ≤ absDeg K * err := by
  let c := weight s
  let D' := T / c
  have hc : 0 < c := weight_pos hs
  have ctp := mul_pos hc ht
  let z := fun v => J.ramp v I W D'
  obtain ⟨x, hx⟩ := cp s z D' (ht.le.trans hle)
      (fun v hv => H.cap_ramp (full v hv) (ht.le.trans hle)) _ ctp
  let d v := loss v (z v) x D' t
  let callP := call 0 (hn (aug (ponWt K) A.R A.h s z 0)) (c * t)
  have cb' : (∑ v ∈ s, ponWt K v * call 0 (z v) t) ≤ callP + err := by
    have : (∑ v ∈ s, ponWt K v * call 0 (z v) (c * t / c)) ≤ callP + err :=
      cb (c * t) ctp.le ((le_div_iff₀' hc).mp hle)
    rwa [mul_div_cancel_left₀ _ hc.ne'] at this
  have hm : A.ht x ≤ ↑(err - ∑ v ∈ s, ponWt K v * d v) := by
    refine hx.trans (WithTop.coe_le_coe.mpr ?_)
    change _ - callP ≤ _
    simp only [d, loss, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    change _ ≤ err - (_ + c * _)
    linarith
  have hn (v) (_ : v ∈ s) : 0 ≤ ponWt K v * d v :=
    mul_nonneg (ponWt_pos _ _).le (loss_nonneg _ x ht.le hle)
  refine ⟨x, hm.trans (WithTop.coe_le_coe.mpr (sub_le_self _ (Finset.sum_nonneg hn))), ?_⟩
  intro v hv
  have : (↑(0 : ℝ) : WithTop ℝ) ≤ A.ht x := by simpa using A.ht_nonneg x
  have : ponWt K v * d v ≤ err :=
    (Finset.single_le_sum hn hv).trans (sub_nonneg.mp (WithTop.coe_le_coe.mp (this.trans hm)))
  rwa [ponWt, one_div, ← div_eq_inv_mul, div_le_iff₀' (absDeg_pos K)] at this

end OAI.NumberTheory.HeckeWeil.Interp
