module

public import OAI.NumberTheory.RankCircuits.XL.EC.Shoal

namespace OAI.NumberTheory.RankCircuits.XL.EC
namespace Low
open Reef WeierstrassCurve

theorem row' {d : ℕ} {R : Sail ℚ d} (nd : Near d) (h : 4 • R ≠ 0) :
    ∃ S, 2 • (4 • S) = 4 • R := by
  have dn := nd.pos
  obtain ⟨A,e,pos⟩ : ∃ A, 4 • A = 4 • R ∧ 0 < A.x := by
    obtain ⟨n,x,_⟩ := paddle (wake h)
    rcases x.lt_or_gt with neg|pos
    · obtain ⟨T,t,e,y⟩ := sail nd (-(16*(d : ℚ))) 0 (by ring)
      have u := shift R (anchor y)
      obtain ⟨z,v,_⟩ := paddle (wake (u.symm ▸ h))
      have p := mul_pos_of_neg_of_neg neg
        (show T.x < 0 by rw [e]; exact neg_lt_zero.mpr (by positivity))
      exact ⟨R+T,u,((mul_nonneg_iff_of_pos_left p).mp (line_zero n t z).nonneg).lt_of_ne' v⟩
    · exact ⟨R,rfl,pos⟩
  obtain ⟨A,e,s⟩ : ∃ A', 4 • A' = 4 • R ∧ IsSquare A'.x := by
    obtain ⟨a,_⟩ := paddle (wake (e.symm ▸ h))
    rcases first nd pos (wave A) with s|⟨rfl,s⟩
    · exact ⟨A,e,s⟩
    obtain ⟨T,t,f,b⟩ := twenty
    have u := (shift A b).trans e
    obtain ⟨z,_⟩ := paddle (wake (u.symm ▸ h))
    have sq := line_zero a t z
    rw [f] at sq
    exact ⟨A+T,u,cancel s (by positivity) sq⟩
  obtain ⟨A,e,b,c⟩ : ∃ A', 4 • A' = 4 • R ∧ IsSquare (A'.x+16*d) ∧ IsSquare (A'.x+25*d) := by
    obtain ⟨a,x,_⟩ := paddle (wake (e.symm ▸ h))
    have pos := s.nonneg.lt_of_ne' x
    rcases second nd pos (wave A) s with ok|⟨b,c⟩
    · exact ⟨A,e,ok⟩
    obtain ⟨T,t,f,y⟩ := sail nd (0:ℚ) 0 (by simp)
    have u := (shift A (anchor y)).trans e
    obtain ⟨z,_⟩ := paddle (wake (u.symm ▸ h))
    refine ⟨A+T,u,cancel b (by positivity) ?_,cancel c (by positivity) ?_⟩
    · simpa only [f,zero_add] using line_sq a t z (16*d) (by simp)
    · simpa only [f,zero_add] using line_sq a t z (25*d) (by simp)
  obtain ⟨a,_,x,z⟩ := paddle (wake (e.symm ▸ h))
  have s : IsSquare A.x := by
    apply cancel (b.mul c) (mul_ne_zero x z)
    rw [mul_comm,← mul_assoc]
    exact wave A
  obtain ⟨S,f⟩ := halve nd a s b c
  exact ⟨S,by rw [smul_comm,f,e]⟩

end Low
end OAI.NumberTheory.RankCircuits.XL.EC
