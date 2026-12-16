import SurfaceDevelopingCovectorChart
import SurfaceDevelopingOrientationSign
import SurfaceMorseCenteredChart
import SurfaceCriticalCircleRadius
import InverseAdjointDerivative

noncomputable section

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

open Function Filter Set Metric TauCeti unitInterval
open scoped ContDiff Manifold Topology Gradient

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "c" => euclideanTwoToComplex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The actual developing covector on any isolating circle reads the
ambient Morse parity with the sign of its preferred coordinate chart. -/
theorem Data.oriented_local_winding_eq_morseSign
    (d : Data M) (g : C^∞⟮𝓡 2, d.Space; 𝓘(ℝ), ℝ⟯) (hg : IsMorse (𝓡 2) g)
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hκo : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      standardDevelopingOrientation κ x)
    {x : M} (D : InteriorCoordinateDisk x) (hD : D.chart = chartAt H x)
    (hx : surfaceDevelopingCovector κ (g ∘ d.inclusion) x = 0)
    (hiso : D.closedDisk ∩ {y | surfaceDevelopingCovector κ (g ∘ d.inclusion) y = 0} = {x})
    {r : ℝ} (hr : 0 < r) (hrD : r < D.radius)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ t : I, (γ t : ℂ) =
      (let J := extChartAt HS x
       let F := fun w : ℂ => surfaceDevelopingCovector κ (g ∘ d.inclusion) (J.symm (euclideanTwoToComplex.symm w))
       let z₀ := c (J x)
       let w := circleMap z₀ r ((2 * Real.pi) * (t : ℝ) - Real.pi)
       F w / ‖F w‖)) :
    (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
      (l.signAt x x : ℤ) * circleWinding γ =
      (-1 : ℤ)^manifoldMorseIndex (𝓡 2) g (d.inclusion x) := by
  let Q := centeredPreferredChartInverse x
  let K := c ∘ κ ∘ Q
  let u := (g ∘ d.inclusion) ∘ Q
  let f := surfaceDevelopingCovector κ (g ∘ d.inclusion)
  let F := f ∘ Q
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let B := fderiv ℝ K 0
  let A := B.inverse.adjoint
  let s : ℤ := (_root_.Orientation.signBasis l.modelOrientation
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) * (l.signAt x x : ℤ)
  have hκi (y : M) := (hκo y).isInvertible_mfderiv
  have hκI (y : M) := (hκi y).injective
  have hf := g.contMDiff.comp d.smooth_inclusion
  have hfC := contMDiff_surfaceDevelopingCovector κ hκ hκI hf
  have hcrit : x ∈ criticalPoints HS (g ∘ d.inclusion) :=
    (surfaceDevelopingCovector_eq_zero_iff κ hκI _ x).mp hx
  have hQ (w : ℂ) (hw : ‖w‖ < D.radius) :=
    centeredPreferredChartInverse_smooth_invertible D hD hw
  have hQz := hQ 0 (by simpa only [norm_zero] using D.radius_pos)
  have hQ0 : Q 0 = x := centeredPreferredChartInverse_zero x
  have hBz : B = euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (L.comp euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    rw [show B = fderiv ℝ (c ∘ κ ∘ Q) 0 from rfl,
      fderiv_complex_developingChart κ Q 0
        (hκ.mdifferentiableAt (by simp)) (hQz.1.mdifferentiableAt (by simp)),
      mfderiv_centeredPreferredChartInverse_zero D hD, hQ0]
  obtain ⟨C,hC⟩ := hκi x
  let L' : E ≃L[ℝ] E := C
  have hL' : L'.toContinuousLinearMap = L := hC
  let ce := euclideanTwoToComplex.toContinuousLinearEquiv
  let B' := (ce.symm.trans L').trans ce
  have hB' : B'.toContinuousLinearMap = B := by
    rw [hBz,← hL']
    rfl
  have hBi : B.IsInvertible := ⟨B',hB'⟩
  have hAdet : A.toLinearMap.det = L.inverse.toLinearMap.det := by
    change B.inverse.adjoint.toLinearMap.det = _
    rw [complexRealAdjoint_det, ← hB', ← hL', ContinuousLinearMap.inverse_equiv,
      ContinuousLinearMap.inverse_equiv]
    change LinearMap.det (ce.toLinearEquiv.toLinearMap.comp
      (L'.symm.toLinearEquiv.toLinearMap.comp ce.symm.toLinearEquiv.toLinearMap)) = _
    exact LinearMap.det_conj L'.symm.toLinearEquiv.toLinearMap ce.toLinearEquiv
  have hApos : (if 0 < A.toLinearMap.det then (1 : ℤ) else -1) = s := by
    rw [hAdet]
    exact developingInverse_det_sign_eq_chartSign l κ x (hκo x)
  have hA0 : A.toLinearMap.det ≠ 0 := by
    rw [hAdet, ← hL', ContinuousLinearMap.inverse_equiv]
    exact L'.symm.toLinearEquiv.isUnit_det'.ne_zero
  have hK' : ContMDiffAt IC IC ∞ K 0 :=
    euclideanTwoToComplex.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp 0
      (hκ.contMDiffAt.comp 0 hQz.1)
  have hK0 : ContDiffAt ℝ 2 K 0 := hK'.contDiffAt.of_le (by simp)
  obtain ⟨hu,huc,huindex⟩ := d.morseIndex_centeredPreferredChartInverse g hg hcrit D hD
  have hEq : F =ᶠ[𝓝 0] (fun w => (fderiv ℝ K w).inverse.adjoint (∇ u w)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) D.radius_pos] with w hw
    have hw' : ‖w‖ < D.radius := by simpa only [mem_ball, dist_zero_right] using hw
    exact surfaceDevelopingCovector_eq_adjoint_inverse_gradient κ Q w
      (hκ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
      ((hQ w hw').1.mdifferentiableAt (by simp)) (hκi (Q w)) (hQ w hw').2
  have hF : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt F w := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) D.radius_pos] with w hw
    have hw' : ‖w‖ < D.radius := by simpa only [mem_ball, dist_zero_right] using hw
    exact hfC.continuous.continuousAt.comp ((hQ w hw').1.continuousAt)
  have hF0 : F 0 = 0 := (congrArg f hQ0).trans hx
  have hFder : HasFDerivAt F (A.comp (hessianOperator u 0)) 0 :=
    (inverseAdjoint_hasFDerivAt_gradient_at_critical hu huc hK0 hBi).congr_of_eventuallyEq hEq
  obtain ⟨R,hR,hW⟩ := exists_local_circleWinding_eq_morseSign_of_derivative hu huc hF hF0 A hA0 hFder
  let ρ := min R D.radius / 2
  have hρ : 0 < ρ := half_pos (lt_min hR D.radius_pos)
  have hρR : ρ < R := (half_lt_self (lt_min hR D.radius_pos)).trans_le (min_le_left _ _)
  have hρD : ρ < D.radius := (half_lt_self (lt_min hR D.radius_pos)).trans_le (min_le_right _ _)
  obtain ⟨G,hG,hGcl,hG0,hGwind⟩ := hW ρ hρ hρR
  have hrad := D.circleWinding_eq_of_centered_radius hD hfC.continuous hiso
    hr hrD hρ hρD γ (normalizedComplexLoop G hGcl hG0) hγ (by
      intro t
      change (normalizeComplex (G t) (hG0 t) : ℂ) = _
      rw [coe_normalizeComplex,hG]
      rfl)
  have hss : s * s = 1 := Int.isUnit_mul_self
    ((l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).isUnit.mul
      (l.signAt x x).isUnit)
  change s * circleWinding γ = _
  rw [hrad,hGwind,hApos,← mul_assoc,hss,one_mul,← huindex]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.oriented_local_winding_eq_morseSign
