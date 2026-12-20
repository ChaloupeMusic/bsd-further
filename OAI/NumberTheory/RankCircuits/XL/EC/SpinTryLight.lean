module

public import OAI.NumberTheory.RankCircuits.XL.EC.Lamp

namespace OAI.NumberTheory.RankCircuits.XL.EC
open Reef

lemma Garnet.light' {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (h : Garnet E.j) : Beacon E := by
  intro K _ _ l D _ _ t f
  have g := Rudder.beam l t f
  rcases h with j|j
  · exact glow_spill l 1716 (-83824) (by norm_num) (by norm_num) (by rw [j]; norm_num)
      (by exact_mod_cast g)
  · exact glow_spill l (-185484) 31260944 (by norm_num) (by norm_num) (by rw [j]; norm_num)
      (by exact_mod_cast Garnet.via5 g)

lemma Jasper.light' [Geometry] {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic]
    (h : Jasper E.j) : Beacon E := by
  intro K _ _ l D _ _ t f
  have g := beam l t f
  rcases h with j|j|j|j
  · exact glow_spill l (-35235) 3069090 (by norm_num) (by norm_num) (by rw [j]; norm_num)
      (by exact_mod_cast via3 g)
  · exact glow_spill l 3165 (-31070) (by norm_num) (by norm_num) (by rw [j]; norm_num)
      (by exact_mod_cast g)
  · exact glow_spill l (-451875) (-116918750) (by norm_num) (by norm_num) (by rw [j]; norm_num)
      (by exact_mod_cast via5 g)
  · exact glow_spill l (-151875) (-268818750) (by norm_num) (by norm_num) (by rw [j]; norm_num)
      (by exact_mod_cast final3 (via5 g))

end OAI.NumberTheory.RankCircuits.XL.EC
