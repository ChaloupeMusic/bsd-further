/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.MaskPole
public import OAI.NumberTheory.RankCircuits.Square.STA.Dyad
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

open Terrace

variable {A : z.branch}

theorem slot_br_transfer (hs : z.Live s)
    {c} {M₀ N₀ : Swatch}
    (h : (z.slot s x M₀).Budget z.u (z.slot s y N₀) (z.br s A) c)
    (hr : z.r.Mod c) (hm₀ : z.Worn M₀) (hn₀ : z.Worn N₀)
    (hm : z.Worn M) (hn : z.Worn N) (hc : z.CheapB A)
    (k : z.Route s M N A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) c :=
  z.slot_transfer hs hs h hr hm₀ hn₀ hm hn fun p hp =>
    ⟨_,z.slot_spec_br hs hp x y (hm p hp) (hn p hp) hc (k p hp)⟩
theorem slot_br_dyad (hs : s.Mod z.u) (hd : z.Dyad s)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M) (hn : z.Worn N)
    (ha : z.OkB A) (w : x + z.htB A ≤ₐ[z.u.v] y) (k : z.Route s M N A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) (z.tax s) := by
  have hy' : z.u.Mod (x + z.htB A) := by xtrop
  have ls : z.Live s := by xtrop
  have hc : z.CheapB A := by xtrop [z.priceB_le ha]
  have ho := z.worn_canon.untwist (seat z s)
  have h : (z.slot s x M).Budget z.u (z.slot s (x + z.htB A) N) (z.br s A) (z.tax s) := by
    apply z.slot_br_transfer ls _ (by xtrop) ho (z.worn_advance ho) hm hn hc k
    rw [z.slot_eq ls,z.slot_eq ls]
    refine (Ticket.dyad_pole _ _ hd ha hc ?_).coarsen (by xtrop)
    rw [widen_at z s hx,widen_at z s hy']
    xtrop
  simpa only [Hom.id_comp,add_zero] using (z.slot_width hs hy' hy hn w).comp h

private theorem via_dyad (hs : s.Mod z.u)
    (hy : z.u.Mod y) (hm : z.Worn M) (hn : z.Worn N)
    (ha : z.OkB A) (hc : z.CheapB A)
    (w : s.mu + z.htB A ≤ₐ[z.u.v] y) (k : z.Route s M N A) :
    (z.slot s s.mu M).Budget z.u (z.slot s y N) (z.br s A) (6 * z.tax s) := by
  have ls : z.Live s := by xtrop
  apply z.slot_br_transfer ls _ (by xtrop) z.worn_canon z.worn_sep hm hn hc k
  obtain ⟨t,i,ht,tax,d⟩ := z.dyad_above_cost hs
  have lt : z.Live t := by xtrop
  have hx : z.u.Mod s.mu := by xtrop
  have b := z.slot_br_dyad ht d hx hy z.worn_canon z.worn_sep ha w (OkB.route_sep_from ha _)
  have a := (z.slot_ev ht ls.mu hx (by xtrop)).comp (z.slot_critical hs)
  have g := ((z.slot_res lt i hy z.worn_sep).comp b).comp a
  rw [Hom.comp_id,z.res_br lt i hc,Hom.comp_assoc,z.res_ev lt i ls.mu,z.ev_self ls,Hom.comp_id] at g
  exact g.relax (by xtrop -triggers only [tax])

/-- To bound a commuting map it suffices to bound it on twisted
modes and a translated pair of widths. -/
theorem slot_shift_to (hs : s.Mod z.u) (ht : t.Mod z.u)
    {x' y' : ℝˢ} (hx : z.u.Mod x) (hy : z.u.Mod y) (hx' : z.u.Mod x')
    (eq : x' - x =ₐ[z.u.v] y' - y)
    (hm : z.Worn M) (hn : z.Worn N)
    {f : z.X s ⟶ₕ z.X t} {c}
    (sq : ∀ e, z.Cheap (z.powMat z.q e) →
      f.comp (z.ver s (z.powMat z.q e)) = (z.ver t (z.powMat z.q e)).comp f)
    (h : ∀ e, z.Worn (M.twist z.q e) → z.Worn (N.twist z.q e) →
      (z.slot s x' (M.twist z.q e)).Budget z.u (z.slot t y' (N.twist z.q e)) f c) :
    (z.slot s x M).Budget z.u (z.slot t y N) f c := by
  obtain ⟨e,he⟩ : ∃ e, x + z.fare z.q e =ₐ[z.u.v] x' := by
    use z.step z.q (x'-x) - (z.step z.q (x-x') : ℤˢ)
    rw [z.fare_sub_exp]; xtrop
  have de : z.d.Mod (z.load e) := by xtrop
  have g := h e (hm.twist _ de) (hn.twist _ de)
  have a := z.slot_twist hs z.q_mem hx hx' hm he
  have ey : y + z.fare z.q e =ₐ[z.u.v] y' := by xtrop
  have b := z.slot_twist_back ht z.q_mem hy (by xtrop) hn ey
  have v := b.comp (g.comp a)
  rwa [sq e (by xtrop),← Hom.comp_assoc,
    (z.turn_inverse (by xtrop) (by xtrop)).2,Hom.id_comp,zero_add,add_zero] at v

theorem slot_br (hs : s.Mod z.u)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M) (hn : z.Worn N)
    (ha : z.OkB A) (w : x + z.htB A ≤ₐ[z.u.v] y) (k : z.Route s M N A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) (6 * z.tax s) := by
  have hc : z.CheapB A := by xtrop [z.priceB_le ha]
  refine z.slot_shift_to (x' := s.mu) (y' := s.mu - x + y)
    hs hs hx hy (by xtrop) (by xtrop) hm hn ?_ ?_
  · intro e he
    exact z.br_scalar_comm (by xtrop) he hc
  · intro e hm' hn'
    exact z.via_dyad hs (by xtrop) hm' hn' ha hc (by xtrop) (k.twist _ _)

end Station
end OAI.NumberTheory.RankCircuits.Square
