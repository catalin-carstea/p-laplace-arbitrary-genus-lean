import Proof.WolffProfile
import WolffDevelopedFastDivergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual developed-to-adapted coordinates (X,Y). The slow phase
correction is added to y/h before evaluating the polar profile. -/
def wolffDevelopedAdaptedMap {p : ℝ} (hp : 1 < p) (h : ℝ) (b θ : E → ℝ) (x : E) : E :=
  let s := x 1 / h + θ x
  WithLp.toLp 2 ![x 0 + h * b x + h * Real.log (amplitude hp s),
    (-h / Real.sqrt (p - 1)) * phase hp s]

theorem contDiff_wolffDevelopedAdaptedMap {p : ℝ} (hp : 1 < p) (h : ℝ)
    (b θ : E → ℝ) (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (wolffDevelopedAdaptedMap hp h b θ) := by
  let s := fun x : E => x 1 / h + θ x
  have hs : ContDiff ℝ ∞ s := ((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.div_const h).add hθ
  have hAmp : ContDiff ℝ ∞ (fun x => amplitude hp (s x)) := ((amplitude_smooth hp).of_le le_top).comp hs
  have hlog := hAmp.log (fun x => (amplitude_pos hp (s x)).ne')
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  apply L.contDiff.comp
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.add (contDiff_const.mul hb)).add
      (contDiff_const.mul hlog))
  · exact contDiff_const.mul (((phase_smooth hp).of_le le_top).comp hs)

theorem sub_wolffDevelopedAdaptedMap_div {p : ℝ} (hp : 1 < p) {h : ℝ} (hh : h ≠ 0)
    (b θ : E → ℝ) (x : E) :
    (x 0 - wolffDevelopedAdaptedMap hp h b θ x 0) / h =
      -b x - Real.log (amplitude hp (x 1 / h + θ x)) := by
  change (x 0 - (x 0 + h * b x + h * Real.log (amplitude hp (x 1 / h + θ x)))) / h = _
  field_simp [hh]
  ring

#print axioms contDiff_wolffDevelopedAdaptedMap
#print axioms sub_wolffDevelopedAdaptedMap_div
end PLaplaceGenus.Wolff
