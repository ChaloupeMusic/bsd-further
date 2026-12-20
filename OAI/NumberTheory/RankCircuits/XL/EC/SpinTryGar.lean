module

public import OAI.NumberTheory.RankCircuits.XL.EC.Garnet

namespace OAI.NumberTheory.RankCircuits.XL.EC
namespace Garnet

variable {K : Type} [Field K] [CharZero K] (G : Gold K)
include G

lemma shaped' (g r : ℚ) (hr : r^2 = g^2+12*g+144)
    (u : K) (nu : u ≠ 0) (e : (g : K) * u = u^6+10*u^3+5) : Garnet (g ^ 3) := by
  let m := u^4-u^3+2*u^2+u+1
  have eq : (r*u)^2 = m^2*(u^4+2*u^3-u^2+10*u+25) := by
    have a : (r : K)^2 = (g : K)^2+12*(g:K)+144 := by exact_mod_cast hr
    dsimp [m]
    rw [mul_pow,a]
    linear_combination ((g : K)*u+(u^6+10*u^3+5)+12*u)*e
  have nr : (r : K) ≠ 0 := Rat.cast_ne_zero.mpr (by nlinarith [sq_nonneg (g+6)])
  have nm : m ≠ 0 := by
    intro z
    rw [z] at eq
    simp [nu,nr] at eq
  rcases solid G u (petal G u (r*u/m) nu (by rw [div_pow,eq,mul_div_cancel_left₀ _ (pow_ne_zero _ nm)])) g e with rfl|rfl
  · left; norm_num
  · right; norm_num

omit G in
theorem classify' {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (j : E.j ≠ 0) (rich : Rich E.a₄ E.a₆) (c : Coral E) : Garnet E.j := by
  obtain ⟨g,g3,h⟩ := c.embers
  obtain ⟨r,hr⟩ := h (richNotSquare rich)
  obtain ⟨K,_,_,⟨G⟩,⟨gy⟩⟩ := rich
  have ng : (g : K) ≠ 0 :=
    Rat.cast_ne_zero.mpr (by kron_ideal [j,g3])
  obtain ⟨nt,e⟩ := gy.j (j := (g : K)^3) (by exact_mod_cast short_nd E)
    (by exact_mod_cast (congrArg (· * _) g3).trans (short_j E))
  let u := (gy.t^2+10*gy.t+5)/(g : K)
  have u3 : u^3 = gy.t := by dsimp [u]; field_simp; kron_ideal [e]
  rw [← g3]
  refine shaped G g r hr u (by kron_ideal [nt,u3]) ?_
  rw [show (6:ℕ) = 3*2 from rfl,pow_mul,u3]
  exact mul_div_cancel₀ _ ng

end Garnet
end OAI.NumberTheory.RankCircuits.XL.EC
