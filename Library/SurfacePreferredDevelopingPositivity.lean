import SurfacePreferredDevelopingSign

noncomputable section

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "HS" => 𝓡∂ 2
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IE" => 𝓡 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- A positive preferred chart reads a positively oriented developing
map with positive determinant all the way to the physical face. -/
theorem preferredSurface_developing_det_pos_of_sign
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (κ : M → E) (α x : M) (hx : x ∈ (chartAt H α).source)
    (hκ : Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.model (I := IE) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp))
      κ x)
    (hSign : l.sign α ⟨x,hx⟩ = 1) :
    0 < (fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) (extChartAt HS α).target
      (extChartAt HS α x)).det := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  obtain ⟨D,hD,hOr⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 hκ
  let η := (trivializationAt E (TangentSpace HS) α).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  let L := η.symm.trans D
  have hx' : x ∈ (extChartAt HS α).source := by simpa only [extChartAt_source] using hx
  have hTarget := (extChartAt HS α).map_source hx'
  have hκDiff := mdifferentiableAt_of_isInvertible_mfderiv ⟨D,hD⟩
  have hDerivative : fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) (range HS)
      (extChartAt HS α x) = L.toContinuousLinearMap := by
    have h := TauCeti.fderivWithin_comp_extChartAt_symm (𝕜 := ℝ) (I := HS) (f := κ) α hx'
    have hη0 : (trivializationAt E (TangentSpace HS) α).symmL ℝ x =
        η.symm.toContinuousLinearMap :=
      (Bundle.Trivialization.symm_continuousLinearEquivAt_eq'
        (trivializationAt E (TangentSpace HS) α)
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).symm
    have hη1 := TangentBundle.symmL_trivializationAt_eq_core (I := HS) hx
    have hη : (show E →L[ℝ] E from η.symm.toContinuousLinearMap) =
        tangentCoordChange HS α x x := hη0.symm.trans hη1
    rw [h, ← hη]
    change (show E →L[ℝ] E from mfderiv HS IE κ x).comp
      (show E →L[ℝ] E from η.symm.toContinuousLinearMap) = _
    exact congrArg (fun A : E →L[ℝ] E => A.comp
      (show E →L[ℝ] E from η.symm.toContinuousLinearMap)) hD.symm
  have hm := l.mapOrientation_orientationAt hx
  rw [Bundle.Trivialization.mapOrientation_apply] at hm
  have hChart : l.chartOrientation α ⟨x,hx⟩ = B.orientation := by
    simp [Manifold.OrientationLift.chartOrientation_eq_ite,hl,hSign,B]
  have hOrient : Orientation.map (Fin 2) L.toLinearEquiv B.orientation = B.orientation := by
    calc
      _ = Orientation.map (Fin 2) L.toLinearEquiv (l.chartOrientation α ⟨x,hx⟩) :=
        congrArg (Orientation.map (Fin 2) L.toLinearEquiv) hChart.symm
      _ = _ := by
        change Orientation.map (Fin 2) ((η.symm.trans D).toLinearEquiv)
          (l.chartOrientation α ⟨x,hx⟩) = _
        rw [← hm, ContinuousLinearEquiv.trans_toLinearEquiv, Orientation.map_trans]
        rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← Orientation.map_symm]
        have hη : (trivializationAt E (TangentSpace HS) α).linearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx) = η.toLinearEquiv := rfl
        rw [hη, Equiv.symm_apply_apply]
        rw [Manifold.Orientation.orientationAt_model] at hOr
        exact hOr
  have hPos := (Orientation.map_eq_iff_det_pos_of_card_eq_finrank B.orientation L.toLinearEquiv
    (by simp)).1 hOrient
  have hComp : DifferentiableWithinAt ℝ (κ ∘ (extChartAt HS α).symm) (range HS)
      (extChartAt HS α x) := by
    apply MDifferentiableWithinAt.differentiableWithinAt
    have hk : MDifferentiableAt HS IE κ ((extChartAt HS α).symm (extChartAt HS α x)) := by
      rwa [(extChartAt HS α).left_inv hx']
    exact hk.comp_mdifferentiableWithinAt _
      (mdifferentiableWithinAt_extChartAt_symm hTarget)
  rw [fderivWithin_subset (extChartAt_target_subset_range α)
    (uniqueDiffOn_extChartAt_target α _ hTarget) hComp,hDerivative]
  exact hPos

/-- Every chart in the chosen positive preferred atlas supplies the
determinant bound used by the measured finite atlas. -/
theorem surface_preferredDeveloping_det_pos
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (κ : M → E)
    (hκ : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      (Manifold.Orientation.model (I := IE) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp))
      κ x)
    (hSign : ∀ α (x : (chartAt H α).source), l.sign α x = 1) :
    ∀ α q, q ∈ (extChartAt HS α).target →
      0 < (fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) (extChartAt HS α).target q).det := by
  intro α q hq
  let x := (extChartAt HS α).symm q
  have hx : x ∈ (chartAt H α).source := by
    simpa only [x,extChartAt_source] using (extChartAt HS α).map_target hq
  have hRead := preferredSurface_developing_det_pos_of_sign l hl κ α x hx (hκ x) (hSign α ⟨x,hx⟩)
  rwa [show extChartAt HS α x = q from (extChartAt HS α).right_inv hq] at hRead

end PLaplaceGenus

#print axioms PLaplaceGenus.preferredSurface_developing_det_pos_of_sign
#print axioms PLaplaceGenus.surface_preferredDeveloping_det_pos
