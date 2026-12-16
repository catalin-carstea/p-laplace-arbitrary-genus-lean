import SurfaceMeasuredFaceCoordinates
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Boundary.InducedOrientation

noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- Positive developing coordinate determinant in an actual preferred
chart identifies that chart's source-indexed orientation sign. -/
theorem preferredSurface_sign_eq_one_of_developing_det
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (κ : M → E) (α x : M) (hx : x ∈ (chartAt H α).source)
    (hκ : Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.model (I := 𝓡 2) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp))
      κ x)
    (hdet : 0 < (fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) (range (HS))
      (extChartAt HS α x)).det) :
    l.sign α ⟨x,hx⟩ = 1 := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  obtain ⟨D, hD, hOr⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hκ
  let η := (trivializationAt E (TangentSpace HS) α).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  let L := η.symm.trans D
  have hd : fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) (range (HS))
        (extChartAt HS α x) = L.toContinuousLinearMap := by
    have h := TauCeti.fderivWithin_comp_extChartAt_symm (𝕜 := ℝ) (I := HS) (f := κ) α
      (by simpa only [extChartAt_source] using hx)
    have hη0 : (trivializationAt E (TangentSpace HS) α).symmL ℝ x =
        η.symm.toContinuousLinearMap :=
      (Bundle.Trivialization.symm_continuousLinearEquivAt_eq'
        (trivializationAt E (TangentSpace HS) α)
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm
    have hη1 := TangentBundle.symmL_trivializationAt_eq_core (I := HS) hx
    have hη : (show E →L[ℝ] E from η.symm.toContinuousLinearMap) =
        tangentCoordChange HS α x x := hη0.symm.trans hη1
    rw [h, ← hη]
    change (show E →L[ℝ] E from mfderiv HS (𝓡 2) κ x).comp
      (show E →L[ℝ] E from η.symm.toContinuousLinearMap) = _
    exact congrArg (fun A : E →L[ℝ] E => A.comp
      (show E →L[ℝ] E from η.symm.toContinuousLinearMap)) hD.symm
  have hm := l.mapOrientation_orientationAt hx
  rw [Bundle.Trivialization.mapOrientation_apply] at hm
  have hOrient : Orientation.map (Fin 2) L.toLinearEquiv (l.chartOrientation α ⟨x,hx⟩) =
      B.orientation := by
    change Orientation.map (Fin 2) ((η.symm.trans D).toLinearEquiv)
      (l.chartOrientation α ⟨x,hx⟩) = _
    rw [← hm, ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm]
    have hη : (trivializationAt E (TangentSpace HS) α).linearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) = η.toLinearEquiv := rfl
    rw [hη, Equiv.symm_apply_apply]
    rw [Manifold.Orientation.orientationAt_model] at hOr
    exact hOr
  rw [hd] at hdet
  have hKeep : Orientation.map (Fin 2) L.toLinearEquiv B.orientation = B.orientation :=
    (Orientation.map_eq_iff_det_pos_of_card_eq_finrank B.orientation L.toLinearEquiv (by simp)).2 hdet
  have hc : l.chartOrientation α ⟨x,hx⟩ = B.orientation :=
    (Orientation.map (Fin 2) L.toLinearEquiv).injective (hOrient.trans hKeep.symm)
  rw [Manifold.OrientationLift.chartOrientation_eq_ite, hl] at hc
  by_contra hn
  rw [ite_eq_right hn] at hc
  exact (Module.Ray.ne_neg_self B.orientation) hc.symm

set_option maxHeartbeats 4800000 in
/-- A positive derivative on a uniquely differentiable reference window
gives exactly the same preferred-chart orientation sign. -/
theorem preferredSurface_sign_eq_one_of_developing_detWithin
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (κ : M → E) (α x : M) (hx : x ∈ (chartAt H α).source)
    (hκ : Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.model (I := 𝓡 2) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp))
      κ x)
    {W : Set E} (hW : W ⊆ range (HS)) (hWD : UniqueDiffWithinAt ℝ W (extChartAt HS α x))
    (hdet : 0 < (fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) W
      (extChartAt HS α x)).det) :
    l.sign α ⟨x,hx⟩ = 1 := by
  have hx' : x ∈ (extChartAt HS α).source := by simpa only [extChartAt_source] using hx
  obtain ⟨D,hD,_⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hκ
  have hmd := mdifferentiableAt_of_isInvertible_mfderiv ⟨D,hD⟩
  have hComp : DifferentiableWithinAt ℝ (κ ∘ (extChartAt HS α).symm) (range (HS))
      (extChartAt HS α x) := by
    apply MDifferentiableWithinAt.differentiableWithinAt
    have hm : MDifferentiableAt HS (𝓡 2) κ ((extChartAt HS α).symm (extChartAt HS α x)) := by
      rwa [(extChartAt HS α).left_inv hx']
    exact hm.comp_mdifferentiableWithinAt _
      (mdifferentiableWithinAt_extChartAt_symm ((extChartAt HS α).map_source hx'))
  rw [fderivWithin_subset hW hWD hComp] at hdet
  exact preferredSurface_sign_eq_one_of_developing_det l hl κ α x hx hκ hdet

#print axioms preferredSurface_sign_eq_one_of_developing_detWithin
#print axioms preferredSurface_sign_eq_one_of_developing_det

end PLaplaceGenus
