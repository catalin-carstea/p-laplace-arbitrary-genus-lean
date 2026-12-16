import SurfaceIntrinsicMetric
import WolffDevelopedMetricFluxTransport

noncomputable section

open Matrix TauCeti
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix

namespace PLaplaceGenus

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2

/-- The intrinsic conformal identity gives the exact pullback matrix in
the original chart including the physical face. -/
theorem intrinsicChartPlaneMetric_eq_conformal_developingGram
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (g : IntrinsicMetric M) (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (logFactor : M → ℝ)
    (hG : ∀ x (v w : TangentSpace HS x), g.inner x v w =
      Real.exp (2 * logFactor x) * @inner ℝ E _ (mfderiv HS IE κ x v) (mfderiv HS IE κ x w))
    (c : RelativelyCompactSurfaceChart M) (q : E) :
    let P := surfaceDevelopingJacobian κ c q
    intrinsicChartPlaneMetric g c q =
      Real.exp (2 * logFactor (c.coordinates.symm q)) • (Pᵀ * P) := by
  intro P
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let z := (HS).symm q
  let x := c.chart.symm z
  let v (i : Fin 2) := intrinsicInverseChartDeriv c z (e i)
  have hCol (i : Fin 2) : WithLp.ofLp (mfderiv HS IE κ x (v i)) = P.col i := by
    have h := Wolff.developingJacobian_mulVec_reference κ hκ c q (e i)
    simpa only [P,x,z,v,e,EuclideanSpace.basisFun_apply,PiLp.ofLp_single,Matrix.mulVec_single_one] using h
  ext i j
  change g.inner x (v i) (v j) = Real.exp (2 * logFactor x) * (Pᵀ * P) i j
  have hInner : @inner ℝ E _ (mfderiv HS IE κ x (v i)) (mfderiv HS IE κ x (v j)) =
      P.col j ⬝ᵥ P.col i := by
    have h := EuclideanSpace.inner_eq_star_dotProduct
      (mfderiv HS IE κ x (v i) : E) (mfderiv HS IE κ x (v j) : E)
    simpa only [star_trivial,hCol i,hCol j] using h
  have hGram : P.col j ⬝ᵥ P.col i = (Pᵀ * P) i j := by
    simp only [Matrix.col_apply,dotProduct,Matrix.mul_apply,Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  exact (hG x (v i) (v j)).trans (congrArg (fun s => Real.exp (2 * logFactor x) * s) (hInner.trans hGram))

end PLaplaceGenus

#print axioms PLaplaceGenus.intrinsicChartPlaneMetric_eq_conformal_developingGram
