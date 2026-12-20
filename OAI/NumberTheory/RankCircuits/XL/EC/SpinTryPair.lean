module

public import OAI.NumberTheory.RankCircuits.XL.EC.Glow

namespace OAI.NumberTheory.RankCircuits.XL.EC
open Reef

lemma Full.pair' {F : Type} [Field F] {D : WeierstrassCurve F} (f : Full D) (n : ℕ)
    [Fact (1 < n)] :
    ∃ P Q : Pt D, P ≠ 0 ∧ Q ≠ 0 ∧ n • P = 0 ∧ n • Q = 0 ∧ P.x ≠ Q.x := by
  obtain ⟨g,h⟩ := f n (Nat.ne_of_gt (lt_trans (by decide : 0 < 1) Fact.out))
  have p : g (1,0) ≠ 0 := (map_ne_zero_iff g h).mpr (by simp)
  have q : g (0,1) ≠ 0 := (map_ne_zero_iff g h).mpr (by simp)
  have t (z) : n • g z = 0 := by
    have m : n • z = 0 := by ext <;> simp [nsmul_eq_mul]
    rw [← map_nsmul,m,map_zero]
  refine ⟨_,_,p,q,t _,t _,(Pt.x_eq_iff p q).not.mpr ?_⟩
  rintro (e|e)
  · exact one_ne_zero (congrArg Prod.fst (h e))
  rw [← map_neg] at e
  simpa using congrArg Prod.fst (h e)

end OAI.NumberTheory.RankCircuits.XL.EC
