import SurfaceDevelopingChartLaplacian
import SurfaceQuadraticMetricReadout

noncomputable section

open Function Set Matrix
open scoped ContDiff Manifold Matrix Gradient InnerProductSpace BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The coframe flux agrees pointwise with the canonical quadratic
conductivity of the pullback Euclidean metric. -/
theorem surfaceDevelopingChartFlux_eq_flatConductivity
    (κ : M → E) (c : RelativelyCompactSurfaceChart M) (u : E → ℝ) (q : E) :
    let P := surfaceDevelopingJacobian κ c q
    surfaceDevelopingChartFlux κ c u q =
      WithLp.toLp 2 (conductivity 2 (Pᵀ * 1 * P) 0 *ᵥ WithLp.ofLp (∇ u q)) := by
  let P := surfaceDevelopingJacobian κ c q
  let A := P⁻¹
  let J := |P.det|
  let v := WithLp.ofLp (∇ u q)
  have hInv : ((Pᵀ * 1 * P) : Mat₂)⁻¹ = A * Aᵀ := by
    rw [mul_one, Matrix.mul_inv_rev, ← transpose_nonsing_inv]
  have hJ : Real.sqrt (((Pᵀ * 1 * P) : Mat₂).det) = J := by
    rw [mul_one, det_mul, det_transpose, ← pow_two, Real.sqrt_sq_eq_abs]
  change surfaceDevelopingChartFlux κ c u q = WithLp.toLp 2 (conductivity 2 (Pᵀ * 1 * P) 0 *ᵥ v)
  rw [conductivity_two_eq, hInv, hJ]
  apply WithLp.ofLp_injective
  have hread (i : Fin 2) : fderiv ℝ u q (surfaceDevelopingDualChartVector κ c i q) =
      v ⬝ᵥ (A *ᵥ Pi.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_comm _ _
  simp only [surfaceDevelopingChartFlux, WithLp.ofLp_sum, WithLp.ofLp_smul]
  simp only [hread]
  change (∑ i : Fin 2, (J * (v ⬝ᵥ (A *ᵥ Pi.single i 1))) • (A *ᵥ Pi.single i 1)) =
    (J • (A * Aᵀ)) *ᵥ v
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] <;>
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingChartFlux_eq_flatConductivity
