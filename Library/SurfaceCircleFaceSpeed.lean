import SurfaceMeasuredFaceCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

local instance : IsManifold I₁ ∞ ↥((𝓡∂ 2).boundary M) := isManifold_boundary M
variable [IsManifold I₁ 1 ↥((𝓡∂ 2).boundary M)]

set_option maxHeartbeats 5400000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- An oriented circle tangent read in a positive preferred half-space
chart has strictly negative tangential derivative. The boundary
orientation is the actual outward-first restriction of the ambient lift. -/
theorem hasDerivAt_preferredBoundaryCoordinate_of_positiveFrame
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (α : ↥((𝓡∂ 2).boundary M)) (Q : E₁ → ↥((𝓡∂ 2).boundary M)) (z : E₁)
    (hx : (Q z).val ∈ (chartAt H α.val).source)
    (hsign : l.sign α.val ⟨(Q z).val, hx⟩ = 1)
    (e : E₁ ≃L[ℝ] TangentSpace I₁ (Q z))
    (hQ : HasMFDerivAt I₁ I₁ Q z
      (e.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap))
    (hOr : Orientation.map (Fin 1) e.toLinearEquiv
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation = l.boundary.orientationAt (Q z))
    (C : E₁ ≃L[ℝ] ℝ) (hC : ∀ x, C x = x 0) :
    ∃ s : ℝ, 0 < s ∧
      HasDerivAt (fun t : ℝ => ((chartAt H α.val) (Q (C.symm t)).val).val 1) (-s) (C z) := by
  let B := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  have hx' : Q z ∈ (chartAt E₁ α).source := by
    rw [boundaryChartedSpace_chartAt_source]
    exact hx
  let η := (trivializationAt E₁ (TangentSpace I₁) α).continuousLinearEquivAt ℝ (Q z)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx')
  let L := e.trans η
  have hd : HasFDerivAt (extChartAt I₁ α ∘ Q) L.toContinuousLinearMap z := by
    have h := hQ.hasFDerivAt_extChartAt_comp (e := e.toContinuousLinearMap) hx'
    rw [← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx')] at h
    exact h
  have hB : (B.map L.toLinearEquiv).orientation = l.boundary.chartOrientation α ⟨Q z, hx'⟩ := by
    rw [Module.Basis.orientation_map]
    change Orientation.map (Fin 1) (e.toLinearEquiv.trans η.toLinearEquiv) B.orientation = _
    rw [Orientation.map_trans, hOr]
    have h := l.boundary.mapOrientation_orientationAt hx'
    rw [Bundle.Trivialization.mapOrientation_apply] at h
    exact h
  have hSign : l.boundary.sign α ⟨Q z, hx'⟩ = 1 := by
    rw [Manifold.OrientationLift.boundary_sign]
    exact hsign
  have hDet : L.toLinearEquiv.toLinearMap.det < 0 := by
    have h := l.boundary.signBasis_mul_signAt_mul_abs_det_eq B α hx' L.toLinearEquiv hB
    rw [Manifold.OrientationLift.signAt_of_mem _ hx', hSign,
      Manifold.OrientationLift.boundary_modelOrientation, hl,
      Orientation.halfSpaceBoundaryOrientation_basisFun] at h
    have hBneg : Orientation.signBasis (-B.orientation) B = -1 := by
      rw [Orientation.signBasis_neg, Orientation.signBasis_orientation]
    rw [hBneg] at h
    have hne := L.toLinearEquiv.isUnit_det'.ne_zero
    have ha : 0 < |L.toLinearEquiv.toLinearMap.det| := abs_pos.mpr hne
    norm_num at h
    linarith
  have hd' := C.toContinuousLinearMap.hasFDerivAt.comp z hd
  have hD := (show HasFDerivAt _ _ (C.symm (C z)) by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hd').comp (C z) C.symm.hasFDerivAt
  have hscalar : C (L (C.symm 1)) = L.toLinearEquiv.toLinearMap.det := by
    have h := LinearMap.det_conj L.toLinearEquiv.toLinearMap C.toLinearEquiv
    rw [LinearMap.det_ring] at h
    exact h
  have hDReal : HasDerivAt (C ∘ (extChartAt I₁ α ∘ Q) ∘ C.symm)
      L.toLinearEquiv.toLinearMap.det (C z) := by
    have h : HasDerivAt (C ∘ (extChartAt I₁ α ∘ Q) ∘ C.symm)
        (C (L (C.symm 1))) (C z) := hD.hasDerivAt
    rwa [hscalar] at h
  have hEq : (C ∘ (extChartAt I₁ α ∘ Q) ∘ C.symm) = fun t : ℝ =>
      ((chartAt H α.val) (Q (C.symm t)).val).val 1 := by
    funext t
    change C (chartAt E₁ α (Q (C.symm t))) = _
    rw [hC, boundaryChartedSpace_chartAt_apply, EuclideanHalfSpace.boundaryProj_apply]
    rfl
  exact ⟨-L.toLinearEquiv.toLinearMap.det, neg_pos.mpr hDet, by
    simpa only [neg_neg, ← hEq] using hDReal⟩

#print axioms hasDerivAt_preferredBoundaryCoordinate_of_positiveFrame

end PLaplaceGenus
