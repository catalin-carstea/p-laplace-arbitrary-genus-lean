import Proof.WolffEuclideanModulatedAdaptation
import Proof.WolffAdaptedRelativeProfile

noncomputable section

open Function WithLp Matrix
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The change of the longitudinal exponential across the actual
adapted coordinate map is the reciprocal polar amplitude. -/
theorem exp_sub_euclideanModulatedAdaptation {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (b θ : Plane → ℝ) (x : Plane) :
    Real.exp ((x 0 - euclideanModulatedAdaptation hp h b θ x 0) / h) =
      (Real.exp (b x) * amplitude hp (x 1/h + θ x))⁻¹ := by
  have hs : (x 1 + h * θ x) / h = x 1/h + θ x := by
    rw [add_div, mul_comm h, mul_div_cancel_right₀ _ hh]
  have hread : euclideanModulatedAdaptation hp h b θ x 0 =
      x 0 + h*b x + h*Real.log (amplitude hp (x 1/h + θ x)) := by
    change x 0 + h*b x + h*Real.log (amplitude hp ((x 1 + h*θ x) / h)) = _
    rw [hs]
  rw [hread]
  have he : (x 0 - (x 0 + h*b x + h*Real.log (amplitude hp (x 1/h + θ x)))) / h =
      -(b x + Real.log (amplitude hp (x 1/h + θ x))) := by
    field_simp
    ring
  rw [he, Real.exp_neg, Real.exp_add, Real.exp_log (amplitude_pos hp _)]

/-- The profile covector in developed coordinates and its polar normalization
are related by the same exponential used by the PDE flux. -/
theorem relativeProfile_at_euclideanModulatedAdaptation {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (b θ : Plane → ℝ) (V : ℝ × (Plane × ℝ) → ℝ)
    (Y : Fin 2 → Plane → Plane) (x : Plane) :
    adaptedRelativeProfileCovector hp b θ V Y (h,x,x 1/h) =
      Real.exp ((x 0 - euclideanModulatedAdaptation hp h b θ x 0) / h) •
        profileJetCovector h (profileJetOf (profileProductDirections Y) (V.curry h) (x,x 1/h)) := by
  rw [exp_sub_euclideanModulatedAdaptation hp hh]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.relativeProfile_at_euclideanModulatedAdaptation
