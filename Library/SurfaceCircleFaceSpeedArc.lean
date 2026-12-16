import SurfaceCircleFaceSpeed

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

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The positive speed on a whole preferred face arc comes from the
actual derivative of the same circle parameter and preferred chart. -/
theorem exists_preferredBoundaryCircleSpeed
    [T2Space M] [CompactSpace M] [Nonempty ↥((𝓡∂ 2).boundary M)]
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (α : ↥((𝓡∂ 2).boundary M)) (d : RelativelyCompactSurfaceChart M) (hd : d.chart = chartAt H α.val)
    (r : SurfaceBoundaryRectangle d) (A : SurfaceMeasuredFaceCoordinates d r)
    (C : E₁ ≃L[ℝ] ℝ) (hC : ∀ x, C x = x 0)
    (Q : E₁ → ↥((𝓡∂ 2).boundary M)) (hQ : ContMDiff I₁ I₁ 2 Q)
    {T : Set ℝ} (hT : IsOpen T) (hMaps : MapsTo (Q ∘ C.symm) T A.window)
    (hSign : ∀ t ∈ T, ∀ ht : (Q (C.symm t)).val ∈ (chartAt H α.val).source,
      l.sign α.val ⟨(Q (C.symm t)).val, ht⟩ = 1)
    (hPos : ∀ t ∈ T, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := I₁) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp))
      (Manifold.Orientation.mk l.boundary) Q (C.symm t)) :
    ∃ s : ℝ → ℝ, ContinuousOn s T ∧ (∀ t ∈ T, 0 < s t) ∧
      ∀ t ∈ T, HasDerivAt (A.coordinate ∘ Q ∘ C.symm) (-s t) t := by
  let f := A.coordinate ∘ Q ∘ C.symm
  have hSource (t : ℝ) (ht : t ∈ T) : Q (C.symm t) ∈ (chartAt E₁ α).source := by
    rw [boundaryChartedSpace_chartAt_source, ← hd]
    have h := hMaps ht
    rw [A.window_eq] at h
    exact d.source_subset (d.innerSource_subset_source h.1)
  have hf : f = C ∘ extChartAt I₁ α ∘ Q ∘ C.symm := by
    funext t
    rw [show f t = A.coordinate (Q (C.symm t)) from rfl, A.coordinate_eq]
    change (d.chart (Q (C.symm t)).val).val 1 = C (chartAt E₁ α (Q (C.symm t)))
    rw [hd, hC, boundaryChartedSpace_chartAt_apply, EuclideanHalfSpace.boundaryProj_apply]
    rfl
  have hfSmooth : ContDiffOn ℝ 2 f T := by
    rw [hf, ← contMDiffOn_iff_contDiffOn]
    have hc : ContMDiffOn I₁ I₁ 2 (extChartAt I₁ α) (chartAt E₁ α).source := by
      exact contMDiffOn_chart
    exact C.contDiff.contMDiff.comp_contMDiffOn
      (hc.comp (hQ.comp C.symm.contDiff.contMDiff).contMDiffOn hSource)
  refine ⟨fun t => -deriv f t, (hfSmooth.continuousOn_deriv_of_isOpen hT (by norm_num)).neg, ?_, ?_⟩
  · intro t ht
    let z := C.symm t
    obtain ⟨D, hD, hOr⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).1 (hPos t ht)
    let e := (NormedSpace.fromTangentSpace z).symm.trans D
    have he : HasMFDerivAt I₁ I₁ Q z
        (e.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap) := by
      convert ((hQ z).mdifferentiableAt (by norm_num)).hasMFDerivAt using 1
      ext v
      change D ((NormedSpace.fromTangentSpace z).symm (NormedSpace.fromTangentSpace z v)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (fun L : TangentSpace I₁ z →L[ℝ] TangentSpace I₁ (Q z) => L v) hD
    have hor : Orientation.map (Fin 1) e.toLinearEquiv
        (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation = l.boundary.orientationAt (Q z) := by
      rw [Manifold.Orientation.orientationAt_model] at hOr
      exact hOr
    have hx : (Q z).val ∈ (chartAt H α.val).source := by
      have h := hSource t ht
      rw [boundaryChartedSpace_chartAt_source] at h
      exact h
    obtain ⟨s, hs, hDer⟩ := hasDerivAt_preferredBoundaryCoordinate_of_positiveFrame
      l hl α Q z hx (hSign t ht hx) e he hor C hC
    have hEq : (fun t : ℝ => ((chartAt H α.val) (Q (C.symm t)).val).val 1) = f := by
      funext u
      dsimp only [f, Function.comp_apply]
      rw [A.coordinate_eq]
      change _ = ((d.chart (Q (C.symm u)).val).val 1)
      rw [hd]
    rw [hEq, show C z = t from C.apply_symm_apply t] at hDer
    change 0 < -deriv f t
    rw [hDer.deriv, neg_neg]
    exact hs
  · intro t ht
    have h := ((hfSmooth t ht).contDiffAt (hT.mem_nhds ht)).differentiableAt (by norm_num)
    simpa only [neg_neg] using h.hasDerivAt

#print axioms exists_preferredBoundaryCircleSpeed

end PLaplaceGenus
