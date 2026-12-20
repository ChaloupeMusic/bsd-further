module

public import OAI.NumberTheory.RankCircuits.XL.EC.Shoal

namespace OAI.NumberTheory.RankCircuits.XL.EC
namespace Low
open Reef WeierstrassCurve

theorem fixed_bank' {K : Type} [Field K] [CharZero K] (G : Gold K) {Q : Sail K 1}
    (fx : G.turn Q.x = Q.x) (fy : G.turn Q.y = Q.y) : Bank Q.x := by
  obtain ⟨x,ex⟩ := G.descend fx
  obtain ⟨y,ey⟩ := G.descend fy
  have r := rod Q
  rw [← ex,← ey] at r
  obtain ⟨S,_,s,_⟩ := sail (.inl rfl) x y (by exact_mod_cast r)
  have b := bank_rat S
  rw [s] at b
  rw [← ex]
  unfold Bank at *
  exact_mod_cast b

theorem flipped_flat' {K : Type} [Field K] [CharZero K] (G : Gold K) {Q : Sail K 1}
    (fx : G.turn Q.x = Q.x) (fy : G.turn Q.y = -Q.y) : Q.y = 0 := by
  obtain ⟨x,ex⟩ := G.descend (x := 5*Q.x) (by rw [map_mul,map_ofNat,fx])
  obtain ⟨y,ey⟩ := G.descend (x := 5*(G.d*Q.y)) (by
    rw [map_mul,map_ofNat,map_mul,G.flip,fy,neg_mul_neg])
  have r : (y : K)^2 = x*((x : K)+16*5)*((x : K)+25*5) := by
    rw [ey,ex,mul_pow,mul_pow,G.root,rod,Nat.cast_one]
    ring
  obtain ⟨S,_,_,s⟩ := sail (.inr rfl) x y (by exact_mod_cast r)
  rw [← s,flat_rat,Rat.cast_zero] at ey
  kron_ideal [ey,G.root]

end Low
end OAI.NumberTheory.RankCircuits.XL.EC
