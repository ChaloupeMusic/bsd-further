/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.SlotCode
public import OAI.NumberTheory.RankCircuits.Square.STA.Rent
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

namespace Terrace

variable (z : Station)

@[trop_unfold]
def Here (x : ℝˢ) := z.floorWide ≤ x ∧ x ≤ z.d.v^2

def clamp (x : ℝˢ) := max z.floorWide (min x (z.d.v^2))

@[legal] theorem legal_clamp : Legal (clamp z) := by unfold clamp; legal

theorem here_start : Here z z.floorWide := by xtrop (tier := 0)
theorem here_clamp (x : ℝˢ) : Here z (clamp z x) := by unfold clamp; xtrop (tier := 0)

variable {z}

theorem Here.clamp_eq {x} (h : Here z x) : clamp z x = x := by unfold clamp; xtrop (tier := 0)

theorem Here.ticket {x s} (h : Here z x) (hs : z.Live s) : z.Ticket s x 0 :=
  ⟨hs,by xtrop (tier := 0),z.seat_zero⟩


def Here.rate {x s} (h : Here z x) (hs : z.Live s) : z.G.R :=
  (h.ticket hs).rent - z.G.res' (x/z.d.v) (by xtrop (tier := 0))

@[legal] theorem legal_rate : Legal (@Here.rate z) := by unfold Here.rate; legal

theorem Here.code_rate {x s t} (h : Here z x) (hs : z.Live s) (ht : z.Live t)
    (e : z.slotCode s = z.slotCode t) : h.rate hs = h.rate ht := by
  unfold Here.rate Ticket.rent Scale.res'
  have a := h.ticket hs
  have b := h.ticket ht
  have ker := z.ker_same_slot hs ht a.wide.width e
  have nu := (z.near_slot hs ht e).2.2.2
  rw [le_antisymm (a.base_le_base_code b ker) (b.base_le_base_code a ker.symm)]
  rw [Scale.res_mul (by xtrop (tier := 0)) (by xtrop (tier := 0)),Scale.res_mul (by xtrop (tier := 0)) (by xtrop (tier := 0)),
      show z.G.res s.nu = z.G.res t.nu by xrtrop (tier := 0)]

theorem Here.below_rounded {x s} (h : Here z x) (hs : z.Live s) :
    h.rate hs ≤ₐ[z.r.v] (here_clamp z (z.G.upper (z.G.roundCap x))).rate hs := by
  let m := z.G.upper (z.G.roundCap x)
  have a : x ≤ m ∧ x =ₐ[z.G.v] m := z.G.upper_approx (by xtrop (tier := 0)) (by xtrop (tier := 0))
  have l : x ≤ clamp z m := by unfold clamp; xtrop (tier := 0)
  have e : x =ₐ[z.G.v] clamp z m := by unfold clamp; xtrop (tier := 0)
  have k := here_clamp z m
  unfold Here.rate Scale.res'
  rw [show z.G.res (x/z.d.v) = z.G.res (clamp z m / z.d.v) by
    rw [div_eq_mul_inv,div_eq_mul_inv, Scale.res_mul (by xtrop (tier := 0)) (by xtrop (tier := 0)),
      Scale.res_mul (by xtrop (tier := 0)) (by xtrop (tier := 0)),show z.G.res x = z.G.res (clamp z m) by xrtrop (tier := 0)]]
  xrtrop (tier := 0) [(h.ticket hs).rent_mono (k.ticket hs) l]

variable (z)

open Classical in
theorem exists_peak :
    ∃ w : Slot → ℝˢ, Legal w ∧ ∃ h : ∀ s, Here z (w s),
      ∀ s (hs : z.Live s) y (hy : Here z y), hy.rate hs ≤ₐ[z.r.v] (h s).rate hs := by
  obtain ⟨f,hf⟩ := z.representatives
  let score (i : SlotCode) (j : MeshIndex) :=
    if hs : z.Live (f i) then (here_clamp z (z.G.upper j)).rate hs else 0
  have h : Legal score := by legal
  obtain ⟨u,lu,k⟩ := h.choose_max (by legal)
  refine ⟨fun s => clamp z (z.G.upper (u (z.slotCode s))),by legal,fun _ => here_clamp z _,?_⟩
  intro s hs y hy
  obtain ⟨t,e⟩ := hf s hs
  have a := k (z.slotCode s) (z.G.roundCap y)
  dsimp only [score] at a
  rw [dite_eq_left t, dite_eq_left t] at a
  rw [hy.code_rate hs t e.symm, (here_clamp z _).code_rate hs t e.symm]
  xrtrop (tier := 0) [hy.below_rounded t]

def peak := (exists_peak z).choose

@[legal] theorem legal_peak : Legal (peak z) := (exists_peak z).choose_spec.1

theorem here_peak (s) : Here z (peak z s) := (exists_peak z).choose_spec.2.choose s

variable {z} {s : Slot}

theorem maximize (hs : z.Live s) {y} (hy : Here z y) :
    hy.rate hs ≤ₐ[z.r.v] (here_peak z s).rate hs :=
  (exists_peak z).choose_spec.2.choose_spec s hs y hy

theorem Here.mod {x} (h : Here z x) (hs : z.Live s) :
    ((h.ticket hs).rent : ℝˢ) ≼ₐ[z.floorWide] 1 := by
  xrtrop (tier := 0) [(h.ticket hs).rent_lower,(h.ticket hs).rent_upper]

theorem room (hs : z.Live s) :
    peak z s + 3 * z.floorWide ≤ z.d.v^2 := by
  have h := maximize hs (here_start z)
  unfold Here.rate Scale.res' at h
  xrtrop (tier := 0) [here_peak z s, (here_peak z s).mod hs,(here_start z).mod hs]

theorem level (hs : z.Live s) {x i} (a : z.Ticket s x i)
    (l : peak z s ≤ x) (u : x ≤ peak z s + 3 * z.floorWide) :
    a.rent =ₐ[z.u.v] ((here_peak z s).ticket hs).rent := by
  have hy : Here z x := by xtrop (tier := 0) [here_peak z s,room hs]
  rw [a.rent_eq (hy.ticket hs)]
  have k := maximize hs hy
  unfold Here.rate Scale.res' at k
  have m := here_peak z s
  rw [show x / z.d.v = peak z s / z.d.v + (x - peak z s) / z.d.v by ring,
    Scale.res_add (by xtrop (tier := 0)) (by xtrop (tier := 0))] at k
  xrtrop (tier := 0) [((here_peak z s).ticket hs).rent_mono (hy.ticket hs) l]

variable (z)

def offset (s : Slot) := z.step z.q (peak z s + z.floorWide)
def center (s : Slot) := z.fare z.q (offset z s)
def widen (s : Slot) (x : ℝˢ) := center z s + max (-z.floorWide) (min x z.floorWide)

@[legal] theorem legal_offset : Legal (offset z) := by unfold offset; legal
@[legal] theorem legal_center : Legal (center z) := by unfold center; legal
@[legal] theorem legal_widen : Legal (widen z) := by unfold widen; legal

theorem seat (s : Slot) : z.Seat (offset z s) := by unfold offset; xtrop (tier := 0) [here_peak z s]
theorem bounds (s : Slot) :
    peak z s + z.floorWide ≤ center z s ∧ center z s ≤ peak z s + 2*z.floorWide := by
  unfold center offset
  xtrop (tier := 0) [here_peak z s]

theorem window (s : Slot) (x : ℝˢ) :
    peak z s ≤ widen z s x ∧ widen z s x ≤ peak z s + 3*z.floorWide := by
  unfold widen; xtrop (tier := 0) [bounds z s]

theorem wide (s : Slot) (x : ℝˢ) : z.Wide (widen z s x) := by
  xtrop (tier := 0) [window z s x,here_peak z s]

theorem widen_at (s : Slot) {x} (hx : z.u.Mod x) :
    widen z s x = z.fare z.q (offset z s) + x := by
  unfold widen center
  rw [min_eq_left (by xtrop (tier := 0)), max_eq_right (by xtrop (tier := 0))]

theorem view (hs : z.Live s) (x : ℝˢ) :
    z.Ticket s (widen z s x) (offset z s) :=
  ⟨hs,wide z _ _,seat z _⟩

theorem rent (hs : z.Live s) (x : ℝˢ) :
    (view z hs x).rent =ₐ[z.u.v] ((here_peak z s).ticket hs).rent :=
  level hs _ (window z s x).1 (window z s x).2

end Terrace
end Station
end OAI.NumberTheory.RankCircuits.Square
