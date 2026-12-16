import WolffMetricFluxIntrinsicRead
import SurfaceDevelopingDualFields

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter Matrix MeasureTheory TauCeti TopologicalSpace
open scoped ContDiff Manifold Matrix ENNReal

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Convert a tangent vector in a reference chart to the developing
coordinates, using the same Jacobian that defines the adapted area. -/
theorem developingJacobian_mulVec_reference
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (q : E) (v : E) :
    WithLp.ofLp (Dκ κ (c.chart.symm ((I).symm q)) (intrinsicInverseChartDeriv c ((I).symm q) v)) =
      surfaceDevelopingJacobian κ c q *ᵥ WithLp.ofLp v := by
  let x := c.chart.symm ((I).symm q)
  let D : E →L[ℝ] E := (Dκ κ x).comp (intrinsicInverseChartDeriv c ((I).symm q))
  have hJ : surfaceDevelopingJacobian κ c q = euclideanJacobian D := by
    ext i j
    let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := mfderiv_comp x π.differentiableAt.mdifferentiableAt ((hκ x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, π.fderiv] at h
    change surfaceChartDifferential (π ∘ κ) c q (EuclideanSpace.basisFun (Fin 2) ℝ j) =
      euclideanJacobian D i j
    unfold surfaceChartDifferential
    change (mfderiv I 𝓘(ℝ, ℝ) (π ∘ κ) x).comp (intrinsicInverseChartDeriv c ((I).symm q))
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = _
    rw [h, euclideanJacobian, LinearMap.toMatrix_apply]
    rfl
  rw [hJ]
  exact (LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis D.toLinearMap v).symm

/-- The physical flux vector density transforms by the developing
Jacobian. After dividing by adapted area the intrinsic tangent vector is
independent of the choice of the reference chart. -/
theorem developingReferenceFlux_eq_area_smul
    {p : ℝ} (hp : 1 < p) (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (Dκ κ x))
    (c : RelativelyCompactSurfaceChart M) (q : E) (G B : Mat₂) (σ : ℝ)
    (v w : Covector) (V : TangentSpace I (c.chart.symm ((I).symm q)))
    (hG : G.PosDef) (hP : 0 < (surfaceDevelopingJacobian κ c q).det)
    (hB : B = (surfaceDevelopingJacobian κ c q)⁻¹ᵀ * G * (surfaceDevelopingJacobian κ c q)⁻¹)
    (hw : w = (surfaceDevelopingJacobian κ c q)⁻¹ᵀ *ᵥ v)
    (hV : Dκ κ (c.chart.symm ((I).symm q)) V = WithLp.toLp 2 (σ • fluxVector p B w)) :
    intrinsicInverseChartDeriv c ((I).symm q) (WithLp.toLp 2 (σ • fluxVector p G v)) =
      surfaceDevelopingAreaDensity κ c q • V := by
  let P := surfaceDevelopingJacobian κ c q
  let x := c.chart.symm ((I).symm q)
  apply hImm x
  have hinj : Function.Injective (fun u : TangentSpace 𝓘(ℝ, E) (κ x) =>
      WithLp.ofLp (show E from u)) := (WithLp.equiv 2 _).injective
  apply hinj
  change WithLp.ofLp (Dκ κ x (intrinsicInverseChartDeriv c ((I).symm q)
      (WithLp.toLp 2 (σ • fluxVector p G v)))) =
    WithLp.ofLp (Dκ κ x (surfaceDevelopingAreaDensity κ c q • V))
  rw [developingJacobian_mulVec_reference κ hκ c q]
  rw [map_smul, hV]
  change P *ᵥ (σ • fluxVector p G v) = |P.det| • (σ • fluxVector p B w)
  rw [hB, hw, fluxVector_change_coordinates hp hG hP, abs_of_pos hP, Matrix.mulVec_smul]
  change σ • (P *ᵥ fluxVector p G v) = P.det • (σ • (P.det⁻¹ • (P *ᵥ fluxVector p G v)))
  rw [smul_comm P.det σ, smul_smul P.det P.det⁻¹, mul_inv_cancel₀ hP.ne', one_smul]

#print axioms developingJacobian_mulVec_reference
#print axioms developingReferenceFlux_eq_area_smul
end PLaplaceGenus.Wolff
