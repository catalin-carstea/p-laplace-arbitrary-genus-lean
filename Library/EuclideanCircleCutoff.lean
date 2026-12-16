import EuclideanComplexForm
import PlanarLocalIndexCircle
noncomputable section
set_option maxHeartbeats 4000000
open Complex TauCeti MeasureTheory Set
open scoped Real ContDiff
namespace PLaplaceGenus
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem euclideanTwo_circleCutoff_integral_eq_normalized_index
    (G : ℂ → ℂ) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hψ0 : ∀ θ, ψ (circleMap z₀ a θ) = 0)
    (hψ1 : ∀ θ, ψ (circleMap z₀ b θ) = 1) :
    ∃ (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      (∫ x in euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        extDeriv (fun y => (ψ (euclideanTwoToComplex y) •
          (planarAngularForm (G (euclideanTwoToComplex y))).compContinuousLinearMap
            (fderiv ℝ G (euclideanTwoToComplex y))).compContinuousLinearMap
              euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) x
          ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) =
        (2 * Real.pi) * (circleWinding γ : ℝ) := by
  obtain ⟨F, z, γ, hF, hγ, hi⟩ :=
    planarAngular_circleCutoff_integral_eq_normalized_index G z₀ ha hab hG hG0 ψ hψ hψ0 hψ1
  refine ⟨F, z, γ, hF, hγ, ?_⟩
  rw [euclideanTwo_integral_extDeriv_pullback (η := fun z => ψ z •
    (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z))]
  · exact hi
  · exact ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      (measurableSet_Ici.inter (measurableSet_Iic)))
  · intro w hw
    exact ((hψ w hw).smul ((hG w hw).differentialForm_pullback
      ((planarAngularForm_contDiffAt (hG0 w hw)).of_le (by simp)))).differentiableAt (by norm_num)


#print axioms euclideanTwo_circleCutoff_integral_eq_normalized_index
end PLaplaceGenus
