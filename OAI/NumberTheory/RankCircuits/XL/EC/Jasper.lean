/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.EC.Coral
public import OAI.NumberTheory.RankCircuits.XL.EC.Shoal
import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def Jasper (j : ℚ) : Prop :=
  j = -121945/32 ∨ j = 46969655/32768 ∨ j = -349938025/8 ∨ j = -25/2

variable {K : Type} [Field K]

lemma whirlScale {a b r a' b' : K} (a0 : a' = a*r^2) (b0 : b' = b*r^3) (n : r ≠ 0)
    (g : Gyre a b) : Nonempty (Gyre a' b') := by
  subst a' b'
  refine ⟨⟨g.s*r,g.p*r^2,?_,?_,?_⟩⟩
  · kron_ideal [n,g.apart]
  · linear_combination r^3 * g.rel
  · linear_combination r^4 * g.rel'

namespace Jasper

def A4 (a : K) := 2*a-a^2/3
def A6 (a : K) := a-2*a^2/3+2*a^3/27

variable [CharZero K]

lemma glimpse (G : Gold K) (a : K) (h : a ≠ 0) (k : 4*a ≠ 27)
    (fix : G.turn a = a) (g : Gyre (A4 a) (A6 a)) :
    4*a = -5 ∨ 128*a = 135 ∨ 8*a = -675 ∨ 4*a = 25 := by
  obtain ⟨x,y,ne,rel,f⟩ := g
  unfold A4 A6 at rel f
  obtain ⟨s,rfl⟩ : ∃ s, x = s+2*a/3 := ⟨_,(sub_add_cancel x _).symm⟩
  obtain ⟨p,rfl⟩ : ∃ p, y = p+(s*a/3+a^2/9) := ⟨_,(sub_add_cancel y _).symm⟩
  field_simp at rel f
  have n : p ≠ 0 := by kron_ideal [h,rel,f]
  obtain ⟨v,i⟩ : ∃ v, s^2 = p*v := ⟨s^2/p,(mul_div_cancel₀ _ n).symm⟩
  have j : 4*a = -5*p^2+p*s^2-6*p*s+s^3 := by kron_ideal [rel,f]
  have u : (5-v)*p+(11-2*v)*s-v^2+5*v+5 = 0 := by kron_ideal [rel,f,i,n]
  rcases Low.pool G (-4*v) (4 * (2*(5-v)*s+(11-2*v)*v)) (by kron_ideal [i,u]) with e|⟨d,root,e⟩
  · rcases e with e|e|e|e|e
    · right; left; kron_ideal [i,j,u,e,h,k,n]
    · right; right; right; kron_ideal [i,j,u,e,h,k,n]
    · exfalso; kron_ideal [i,j,u,e,h,k,n]
    · left; kron_ideal [i,j,u,e,h,k,n]
    · right; right; left; kron_ideal [i,j,u,e,h,k,n]
  have q : 8*a = -27*(1+d) ∨ 8*a = 3375+1485*d ∨ a = -1080-486*d := by
    rcases e with e|e
    · left; kron_ideal [i,j,u,root,e,h,k,n]
    · right; kron_ideal [i,j,u,root,e,h,k,n]
  exfalso
  rcases q with z|z|z <;>
    have t := congrArg G.turn z <;>
    simp only [map_mul,map_add,map_neg,map_ofNat,map_one,map_sub,G.flipRoot root,fix] at t <;>
    kron_ideal [z,t,root]

lemma model {E : WeierstrassCurve K} [E.IsShortNF] [E.IsElliptic]
    (j : E.j ≠ 0) {x : K} (h : psi E.a₄ E.a₆ x = 0) :
    ∃ a r, a ≠ 0 ∧ 4*a ≠ 27 ∧ r ≠ 0 ∧
      A4 a = E.a₄*r^2 ∧ A6 a = E.a₆*r^3 ∧
      E.j * (4*a-27) = 256*a*(a-6)^3 := by
  unfold psi at h
  have ha := short_ja.not.mp j
  have nx : x ≠ 0 := by kron_ideal [ha,h]
  have ne : 3*x^2+E.a₄ ≠ 0 := by kron_ideal [nx,h,short_nd E]
  let r := 6*x/(3*x^2+E.a₄)
  have nr : r ≠ 0 := by dsimp [r]; exact div_ne_zero (mul_ne_zero (by norm_num) nx) ne
  let a := 3*x*r
  have e4 : A4 a = E.a₄*r^2 := by dsimp [A4,a,r]; field_simp; ring
  have e6 : A6 a = E.a₆*r^3 := by dsimp [A6,a,r]; field_simp; kron_ideal [h]
  have g : 4*A4 a^3 + 27*A6 a^2 ≠ 0 := by
    rw [e4,e6]; kron_ideal [nr,short_nd E]
  have gj : E.j*(4*A4 a^3 + 27*A6 a^2) = 6912*A4 a^3 := by
    rw [e4,e6]; kron_ideal [short_j E]
  unfold A4 A6 at g gj
  field_simp at g gj
  replace g := (div_ne_zero_iff.mp g).1
  refine ⟨a,r,?_,?_,nr,e4,e6,?_⟩
  · kron_ideal [g]
  · kron_ideal [g]
  · kron_ideal [g,gj]

theorem classify {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (j : E.j ≠ 0) (rich : Rich E.a₄ E.a₆)
    {x} (h : psi E.a₄ E.a₆ x = 0) : Jasper E.j := by
  obtain ⟨a,r,n,k,nr,e4,e6,e⟩ := model j h
  obtain ⟨L,_,_,⟨G⟩,⟨g⟩⟩ := rich
  obtain ⟨z⟩ : Nonempty (Gyre (A4 (a : L)) (A6 (a : L))) :=
    whirlScale (r := (r : L))
      (by simpa [A4, Rat.cast_pow] using congrArg (fun x : ℚ => (x : L)) e4)
      (by simpa [A6, Rat.cast_pow] using congrArg (fun x : ℚ => (x : L)) e6)
      (by exact_mod_cast nr) g
  have : 4*a = -5 ∨ 128*a = 135 ∨ 8*a = -675 ∨ 4*a = 25 := by
    exact_mod_cast glimpse G a (by exact_mod_cast n) (by exact_mod_cast k) (map_ratCast ..) z
  unfold Jasper
  field_simp
  rcases this with b|b|b|b <;> kron_ideal [e,b]

end Jasper
