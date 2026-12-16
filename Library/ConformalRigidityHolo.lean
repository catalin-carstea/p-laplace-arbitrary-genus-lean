import SurfaceCorePremiseSplit
import SurfaceIsothermalTransition
import SurfaceSmoothUpgradeGlobal

/-!
# Conformal rigidity: holomorphy of a conformal self-map in isothermal coordinates

Let `Φ` be a `C¹` self-map of the surface that pulls the conformal structure
`normalizedDensity C` back to itself (`ConformalPullbackEq c Φ C C`). Read `Φ` in a
single surface chart `i` and an isothermal coordinate `e ∘ chartComplexIso` of the
normalized density. At an interior point `p` whose image stays in the chart and at
which `e` normalizes the density both at `p` and at `Φ p`, the reading is complex
differentiable (`cr_differentiableAt_isothermalReading`). The real Jacobian is
`P₂ J P₁⁻¹`, which preserves the identity density (`push_push_eq_one`).
-/

noncomputable section


open Set Filter Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- The reading of a self-map `Φ` in the isothermal coordinate `e ∘ chartComplexIso`
of the surface chart `d`. -/
def crIsoReading (d : RelativelyCompactSurfaceChart M) (e : ℂ ≃ₜ ℂ) (Φ : M → M) (z : ℂ) : ℂ :=
  e (chartComplexIso (d.coordinates (Φ (d.coordinates.symm (chartComplexIso.symm (e.symm z))))))

/-- Planar core: an isothermal reading of a map pushing one normalized density to
another is complex differentiable. -/
theorem cr_differentiableAt_of_isothermal_push {e : ℂ ≃ₜ ℂ} (he : Differentiable ℝ e)
    {T : ChartPlane → ChartPlane} {y : ChartPlane} (hTd : DifferentiableAt ℝ T y)
    {A A' : Mat₂}
    (h₁ : let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A * Pᵀ) = 1)
    (hJ : 0 < (euclideanJacobian (fderiv ℝ T y)).det)
    (hlaw : A' = (euclideanJacobian (fderiv ℝ T y)).det⁻¹ •
      (euclideanJacobian (fderiv ℝ T y) * A * (euclideanJacobian (fderiv ℝ T y))ᵀ))
    (h₂ : let P := complexRealJacobian (fderiv ℝ e (chartComplexIso (T y)))
      0 < P.det ∧ P.det⁻¹ • (P * A' * Pᵀ) = 1) :
    DifferentiableAt ℂ (fun z => e (chartComplexIso (T (chartComplexIso.symm (e.symm z)))))
      (e (chartComplexIso y)) := by
  let φ := chartComplexIso
  obtain ⟨z, hz⟩ : ∃ z, z = e (φ y) := ⟨_, rfl⟩
  rw [← hz]
  have hesz : e.symm z = φ y := by rw [hz]; exact e.symm_apply_apply _
  have hφy : φ.symm (e.symm z) = y := by rw [hesz]; exact φ.symm_apply_apply y
  obtain ⟨hP₁, hP₁A⟩ := h₁
  obtain ⟨hP₂, hP₂A⟩ := h₂
  have hD₁ : LinearMap.det ((fderiv ℝ e (e.symm z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix, hesz]
    exact hP₁.ne'
  let L₁ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₁).toContinuousLinearEquiv
  have hL₁ : (L₁ : ℂ →L[ℝ] ℂ) = fderiv ℝ e (e.symm z) := rfl
  have he₁w : HasFDerivAt e (L₁ : ℂ →L[ℝ] ℂ) (e.symm z) := hL₁ ▸ (he _).hasFDerivAt
  have hinv : HasFDerivAt e.symm (L₁.symm : ℂ →L[ℝ] ℂ) z :=
    HasFDerivAt.of_local_left_inverse e.symm.continuous.continuousAt he₁w
      (Eventually.of_forall fun w => e.apply_symm_apply w)
  have hφs := φ.symm.toContinuousLinearEquiv.hasFDerivAt (x := e.symm z)
  have hT : HasFDerivAt T (fderiv ℝ T y) (φ.symm (e.symm z)) := by
    rw [hφy]; exact hTd.hasFDerivAt
  have hφ := φ.toContinuousLinearEquiv.hasFDerivAt (x := T y)
  have he₂' := (he (φ (T y))).hasFDerivAt
  have hT' : HasFDerivAt (fun w => φ (T (φ.symm (e.symm w))))
      ((φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp ((fderiv ℝ T y).comp
        ((φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
          (L₁.symm : ℂ →L[ℝ] ℂ)))) z := by
    have h1 := hT.comp z (hφs.comp z hinv)
    have h2 : HasFDerivAt φ.toContinuousLinearEquiv
        (φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ) (T (φ.symm (e.symm z))) :=
      φ.toContinuousLinearEquiv.hasFDerivAt
    exact h2.comp z h1
  have he₂'' : HasFDerivAt e (fderiv ℝ e (φ (T y))) (φ (T (φ.symm (e.symm z)))) := by
    rw [hφy]; exact he₂'
  have hτ := he₂''.comp z hT'
  have hK : complexRealJacobian (L₁.symm : ℂ →L[ℝ] ℂ) =
      (complexRealJacobian (fderiv ℝ e (e.symm z)))⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hL₁, ← complexRealJacobian_comp, L₁.coe_comp_coe_symm, complexRealJacobian_id]
  have hD : complexRealJacobian ((fderiv ℝ e (φ (T y))).comp
        ((φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp ((fderiv ℝ T y).comp
          ((φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
            (L₁.symm : ℂ →L[ℝ] ℂ))))) =
      complexRealJacobian (fderiv ℝ e (φ (T y))) * euclideanJacobian (fderiv ℝ T y) *
        (complexRealJacobian (fderiv ℝ e (φ y)))⁻¹ := by
    rw [← complexRealJacobian_chartComplexIso_conj, ← hesz, ← hK, ← complexRealJacobian_comp,
      ← complexRealJacobian_comp]
    rfl
  have hpush := push_push_eq_one hP₁ hJ hP₂ hP₁A hlaw hP₂A
  rw [← hD] at hpush
  have hCL := complexLinear_of_identityDensity_push hpush.1 hpush.2
  let K := ContinuousLinearMap.complexOfReal _ hCL
  have hK' : K.restrictScalars ℝ = _ := rfl
  exact (hasFDerivAt_of_restrictScalars ℝ hτ hK').differentiableAt

omit [T2Space M] in
/-- **Holomorphy of a conformal self-map in an isothermal coordinate.** -/
theorem cr_differentiableAt_isothermalReading (C : SurfaceConductivityDensity c) {Φ : M → M}
    (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    (hconf : SurfaceConductivityDensity.ConformalPullbackEq c Φ C C) {i : ι}
    (hci : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {e : ℂ ≃ₜ ℂ} (he : Differentiable ℝ e)
    {p : M} (hp : p ∈ (c i).source) (hΦp : Φ p ∈ (c i).source) (hint : p ∈ (𝓡∂ 2).interior M)
    (h₁ : let P := complexRealJacobian (fderiv ℝ e (chartComplexIso ((c i).coordinates p)))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (C.coeff i ((c i).coordinates p)) * Pᵀ) = 1)
    (h₂ : let P := complexRealJacobian (fderiv ℝ e (chartComplexIso ((c i).coordinates (Φ p))))
      0 < P.det ∧
        P.det⁻¹ • (P * normalizedDensity (C.coeff i ((c i).coordinates (Φ p))) * Pᵀ) = 1) :
    DifferentiableAt ℂ (crIsoReading (c i) e Φ) (e (chartComplexIso ((c i).coordinates p))) := by
  have hpc : p ∈ (c i).chart.source := (c i).source_subset hp
  have hΦpc : Φ p ∈ (c i).chart.source := (c i).source_subset hΦp
  have hTy : ((c i).coordinates ∘ Φ ∘ (c i).coordinates.symm) ((c i).coordinates p) =
      (c i).coordinates (Φ p) := by
    simp only [Function.comp_apply]
    rw [(c i).chart.extend_left_inv hpc]
  have hTd := chartReading_differentiableAt hΦ hci hci hpc hΦpc hint
  obtain ⟨hJ, hlaw⟩ := hconf i i p hp hΦp hint
  unfold surfaceMapJacobian at hJ hlaw
  rw [← hTy] at h₂ hlaw
  have key := cr_differentiableAt_of_isothermal_push he hTd h₁ hJ hlaw h₂
  simp only [Function.comp_apply] at key
  unfold crIsoReading
  exact key

end PLaplaceGenus

#print axioms PLaplaceGenus.cr_differentiableAt_isothermalReading
