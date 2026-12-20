module

public import OAI.NumberTheory.RankCircuits.XL.EC.Turn

namespace OAI.NumberTheory.RankCircuits.XL.EC
namespace Turn
open Polynomial Halcyon _root_.OAI.NumberTheory.RankCircuits.XL.EC.Star

lemma splash' {A B : ℚ[X]} {R : Type} [CommRing R] [Algebra ℚ R] (t y : R) :
    (sail (crest A B) t).eval (3*y) = 27*psi (aeval t A) (aeval t B) y := by
  simp [sail,crest,psi,map_ofNat]
  ring

lemma second' {A B : ℚ[X]} (n : shock (A.eval 0) (B.eval 0) ≠ 0) (m : Meridian A B) :
    Forecast (crest A B) where
  monic := by
    apply monic_X_pow_add
    compute_degree!
  simple := by
    intro k _ _ z
    have hn := calm n k
    have := (RingHom.charZero_iff (algebraMap ℚ k).injective).mp inferInstance
    simp [sail,crest,map_ofNat,derivative_pow]
    intro h
    unfold shock at hn
    kron_ideal [hn,h]
  obstruct := by
    intro K _ _ _ p
    have : IsUnit (3 : K[X]) := by
      simpa [map_ofNat] using ((isUnit_iff_ne_zero.mpr (show (3:K) ≠ 0 by norm_num)).map C)
    obtain ⟨y,e⟩ := this.dvd (a := p)
    rw [e,splash',aeval_X_left_eq_map,aeval_X_left_eq_map]
    obtain ⟨t⟩ := m K
    exact mul_ne_zero (by norm_num) (t.no_flex _)

end Turn
end OAI.NumberTheory.RankCircuits.XL.EC
