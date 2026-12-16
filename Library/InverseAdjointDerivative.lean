import MorseCriticalReadout
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

open Filter InnerProductSpace TauCeti
open scoped ContDiff Gradient Topology InnerProduct

namespace PLaplaceGenus

private def complexRealAdjoint : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  { toFun := ContinuousLinearMap.adjoint
    map_add' := map_add _
    map_smul' := fun r L => by simp
    cont := ContinuousLinearMap.adjoint.continuous }

theorem complexRealAdjoint_det (L : ℂ →L[ℝ] ℂ) :
    L.adjoint.toLinearMap.det = L.toLinearMap.det := by
  let b := Complex.orthonormalBasisOneI
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]

theorem inverseAdjoint_hasFDerivAt_gradient_at_critical
    {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u 0) (hcrit : IsNondegenerateCriticalPoint u 0)
    {K : ℂ → ℂ} (hK : ContDiffAt ℝ 2 K 0)
    (hK0 : (fderiv ℝ K 0).IsInvertible) :
    HasFDerivAt (fun z => (fderiv ℝ K z).inverse.adjoint (∇ u z))
      ((fderiv ℝ K 0).inverse.adjoint.comp (hessianOperator u 0)) 0 := by
  let A (z : ℂ) := (fderiv ℝ K z).inverse.adjoint
  have hB : ContDiffAt ℝ 1 (fderiv ℝ K) 0 := hK.fderiv_right (by decide)
  have hInv : ContDiffAt ℝ 1 (fun z => (fderiv ℝ K z).inverse) 0 :=
    hK0.contDiffAt_map_inverse.comp 0 hB
  have hA : ContDiffAt ℝ 1 A 0 := by
    change ContDiffAt ℝ 1 (complexRealAdjoint ∘ fun z => (fderiv ℝ K z).inverse) 0
    exact complexRealAdjoint.contDiff.contDiffAt.comp 0 hInv
  have hg := hu.hasFDerivAt_gradient
  have hAp := (hA.differentiableAt (by simp)).hasFDerivAt
  simpa only [A, hcrit.gradient_eq_zero, map_zero, add_zero] using hAp.clm_apply hg

end PLaplaceGenus

#print axioms PLaplaceGenus.complexRealAdjoint_det
#print axioms PLaplaceGenus.inverseAdjoint_hasFDerivAt_gradient_at_critical
