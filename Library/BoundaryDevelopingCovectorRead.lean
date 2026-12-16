import SurfaceDefiningCovectorNormalLine
import WolffDevelopedMetricFluxTransport

noncomputable section

open Function Matrix TauCeti
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix

namespace PLaplaceGenus

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The developed differential on a closed surface chart is the inverse
transpose of the developing Jacobian applied to the intrinsic chart
covector. This formula uses manifold derivatives on the physical face. -/
theorem surfaceDevelopingCovector_eq_chart_inverseTranspose
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (f : M → ℝ)
    (c : RelativelyCompactSurfaceChart M) (q : E)
    (hκI : (mfderiv HS IE κ (c.chart.symm ((HS).symm q))).IsInvertible)
    (hDet : (surfaceDevelopingJacobian κ c q).det ≠ 0) :
    surfaceDevelopingCovector κ f (c.coordinates.symm q) =
      euclideanTwoToComplex (WithLp.toLp 2
        ((surfaceDevelopingJacobian κ c q)⁻¹ᵀ *ᵥ surfaceChartCovector f c q)) := by
  let x := c.chart.symm ((HS).symm q)
  let Q := surfaceDevelopingJacobian κ c q
  let F := surfaceDevelopingCovector κ f x
  let w := WithLp.ofLp (euclideanTwoToComplex.symm F)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hRead : Qᵀ *ᵥ w = surfaceChartCovector f c q := by
    funext j
    let v := intrinsicInverseChartDeriv c ((HS).symm q) (e j)
    have hD : WithLp.ofLp (mfderiv HS IE κ x v) = Q.col j := by
      rw [show WithLp.ofLp (mfderiv HS IE κ x v) =
        Q *ᵥ WithLp.ofLp (e j) from Wolff.developingJacobian_mulVec_reference κ hκ c q (e j)]
      simp only [e, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Matrix.mulVec_single_one]
    have h := real_inner_developingCovector_mfderiv κ f x hκI v
    change ⟪F, euclideanTwoToComplex (mfderiv HS IE κ x v)⟫_ℝ = surfaceChartCovector f c q j at h
    have hC :
        ⟪euclideanTwoToComplex (euclideanTwoToComplex.symm F),
          euclideanTwoToComplex (mfderiv HS IE κ x v)⟫_ℝ =
          ⟪euclideanTwoToComplex.symm F, mfderiv HS IE κ x v⟫_ℝ :=
      euclideanTwoToComplex.inner_map_map (euclideanTwoToComplex.symm F) (mfderiv HS IE κ x v)
    rw [euclideanTwoToComplex.apply_symm_apply] at hC
    have h' : (Q.col j) ⬝ᵥ w = surfaceChartCovector f c q j := calc
      _ = ⟪euclideanTwoToComplex.symm F, (mfderiv HS IE κ x v : E)⟫_ℝ := by
        have hInner := EuclideanSpace.inner_eq_star_dotProduct
          (euclideanTwoToComplex.symm F) (mfderiv HS IE κ x v : E)
        simpa only [star_trivial, hD, w] using hInner.symm
      _ = _ := hC.symm.trans h
    exact h'
  have hInv : Q⁻¹ᵀ * Qᵀ = 1 := by
    rw [← Matrix.transpose_mul,Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hDet),Matrix.transpose_one]
  have hw : Q⁻¹ᵀ *ᵥ surfaceChartCovector f c q = w := by
    rw [← hRead,Matrix.mulVec_mulVec,hInv,Matrix.one_mulVec]
  change F = euclideanTwoToComplex (WithLp.toLp 2 (Q⁻¹ᵀ *ᵥ surfaceChartCovector f c q))
  rw [hw]
  exact (euclideanTwoToComplex.apply_symm_apply F).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingCovector_eq_chart_inverseTranspose
