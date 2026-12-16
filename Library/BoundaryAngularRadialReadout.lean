import SurfaceBoundaryIndexSum
import AngularCurveReadout
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Set Filter TauCeti Complex
open scoped Manifold ContDiff Topology
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M

set_option linter.unusedSectionVars false in
/-- The pointwise angular reading follows from the actual surface curve and
its positive radial normalization, once the boundary velocity is identified. -/
theorem boundaryAngular_readout_of_radial_curve
    {f : M → ℂ} {c : ℝ → ((𝓡∂ 2).boundary M)} {t : ℝ}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (c t))
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (c u : M)) t)
    (v : TangentSpace 𝓘(ℝ, E₁) (c t))
    (hv : mfderiv 𝓘(ℝ, E₁) (𝓡∂ 2) Subtype.val (c t) v =
      mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => (c u : M)) t ((NormedSpace.fromTangentSpace t).symm 1))
    (r : ℝ → ℝ) (F : ℝ → Circle) (hr : DifferentiableAt ℝ r t)
    (hF : DifferentiableAt ℝ (fun u => (F u : ℂ)) t)
    (hr0 : r t ≠ 0) (hradial : ∀ᶠ u in 𝓝 t, f (c u) = (r u : ℂ) * (F u : ℂ)) :
    boundaryRestriction (surfaceAngularForm f) (c t) (fun _ => v) =
      planarAngularForm (F t) (fun _ => deriv (fun u => (F u : ℂ)) t) := by
  rw [boundaryRestriction_apply]
  simp only [hv]
  rw [surfaceAngularForm_curve_readout hf hc]
  have he : (fun u => f (c u)) =ᶠ[𝓝 t] (fun u => (r u : ℂ) * (F u : ℂ)) := hradial
  have hderiv := (hr.hasDerivAt.ofReal_comp.mul hF.hasDerivAt).congr_of_eventuallyEq he
  have hF0 : (F t : ℂ) ≠ 0 := by
    intro h
    have hn := (F t).norm_coe
    rw [h, norm_zero] at hn
    norm_num at hn
  change planarAngularForm (f (c t)) (fun _ => deriv (fun u => f (c u)) t) = _
  have hval : f (c t) = (r t : ℂ) * (F t : ℂ) := hradial.self_of_nhds
  simp only [hval, hderiv.deriv]
  exact planarAngularForm_radial_invariant (F t) (deriv (fun u => (F u : ℂ)) t)
    (r t) (deriv r t) hF0 hr0

/-- The boundary inclusion transports the actual boundary velocity into the
surface curve velocity by the manifold chain rule. -/
theorem boundaryCurve_surface_velocity
    (c : ℝ → ((𝓡∂ 2).boundary M)) (t : ℝ)
    (hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E₁) c t) :
    MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (c u : M)) t ∧
    mfderiv 𝓘(ℝ, E₁) (𝓡∂ 2) Subtype.val (c t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁) c t ((NormedSpace.fromTangentSpace t).symm 1)) =
    mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun u => (c u : M)) t ((NormedSpace.fromTangentSpace t).symm 1) := by
  have hi : MDifferentiableAt 𝓘(ℝ, E₁) (𝓡∂ 2)
      (Subtype.val : (𝓡∂ 2).boundary M → M) (c t) :=
    ((isImmersion_subtypeVal_boundary M).contMDiff (c t)).mdifferentiableAt one_ne_zero
  refine ⟨hi.comp t hc, ?_⟩
  have h := mfderiv_comp t hi hc
  exact (congrArg (fun L => L ((NormedSpace.fromTangentSpace t).symm 1)) h).symm

theorem surfaceBoundaryCoordinate_symm_one :
    surfaceBoundaryCoordinate.symm 1 = surfaceBoundaryBasis 0 := by
  apply surfaceBoundaryCoordinate.injective
  rw [surfaceBoundaryCoordinate.apply_symm_apply]
  symm
  change (Module.Basis.equiv surfaceBoundaryBasis (Module.Basis.singleton (Fin 1) ℝ)
    (Equiv.refl _) (surfaceBoundaryBasis 0)) = 1
  simp

set_option linter.unusedSectionVars false in
/-- A one-dimensional oriented parametrization has the expected velocity
after changing from the Euclidean boundary model to the real parameter. -/
theorem boundaryParametrization_real_velocity
    (Q : E₁ → ((𝓡∂ 2).boundary M)) (t : ℝ)
    (et : E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q (surfaceBoundaryCoordinate.symm t)))
    (hQ : HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) Q (surfaceBoundaryCoordinate.symm t)
      (et.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace (surfaceBoundaryCoordinate.symm t)).toContinuousLinearMap)) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E₁) (fun u => Q (surfaceBoundaryCoordinate.symm u)) t ∧
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁) (fun u => Q (surfaceBoundaryCoordinate.symm u)) t
      ((NormedSpace.fromTangentSpace t).symm 1) = et (surfaceBoundaryBasis 0) := by
  have hC : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E₁) (fun u : ℝ => surfaceBoundaryCoordinate.symm u) t :=
    ((surfaceBoundaryCoordinate.symm.contDiff : ContDiff ℝ 1 surfaceBoundaryCoordinate.symm).contDiffAt.contMDiffAt).mdifferentiableAt (by norm_num)
  refine ⟨hQ.mdifferentiableAt.comp t hC, ?_⟩
  have hchain := mfderiv_comp t hQ.mdifferentiableAt hC
  rw [hQ.mfderiv] at hchain
  change mfderiv 𝓘(ℝ) 𝓘(ℝ, E₁) (fun u => Q (surfaceBoundaryCoordinate.symm u)) t = _ at hchain
  rw [hchain]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [mfderiv_eq_fderiv]
  have hfd : fderiv ℝ (fun u : ℝ => surfaceBoundaryCoordinate.symm u) t =
      surfaceBoundaryCoordinate.symm.toContinuousLinearMap :=
    surfaceBoundaryCoordinate.symm.toContinuousLinearMap.hasFDerivAt.fderiv
  change et ((NormedSpace.fromTangentSpace _)
    ((NormedSpace.fromTangentSpace _).symm ((fderiv ℝ (fun u : ℝ => surfaceBoundaryCoordinate.symm u) t)
      ((NormedSpace.fromTangentSpace t) ((NormedSpace.fromTangentSpace t).symm 1))))) = _
  rw [hfd]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  change et (surfaceBoundaryCoordinate.symm 1) = _
  rw [surfaceBoundaryCoordinate_symm_one]


/-- The oriented boundary coefficient is the angular derivative of the
normalized actual trace curve, with no separate velocity premise. -/
theorem boundaryParametrization_radial_angular_readout
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f)
    (Q : E₁ → ((𝓡∂ 2).boundary M)) (t : ℝ)
    (et : E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q (surfaceBoundaryCoordinate.symm t)))
    (hQ : HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) Q (surfaceBoundaryCoordinate.symm t)
      (et.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace (surfaceBoundaryCoordinate.symm t)).toContinuousLinearMap))
    (r : ℝ → ℝ) (F : ℝ → Circle) (hr : DifferentiableAt ℝ r t)
    (hF : DifferentiableAt ℝ (fun u => (F u : ℂ)) t)
    (hr0 : r t ≠ 0)
    (hradial : ∀ᶠ u in 𝓝 t, f (Q (surfaceBoundaryCoordinate.symm u)) = (r u : ℂ) * (F u : ℂ)) :
    boundaryRestriction (surfaceAngularForm f) (Q (surfaceBoundaryCoordinate.symm t))
      (fun j => et (surfaceBoundaryBasis j)) =
      planarAngularForm (F t) (fun _ => deriv (fun u => (F u : ℂ)) t) := by
  let c : ℝ → ((𝓡∂ 2).boundary M) := fun u => Q (surfaceBoundaryCoordinate.symm u)
  have hv := boundaryParametrization_real_velocity Q t et hQ
  have hs := boundaryCurve_surface_velocity c t hv.1
  have hread := boundaryAngular_readout_of_radial_curve ((hf _).mdifferentiableAt (by norm_num))
    hs.1 (et (surfaceBoundaryBasis 0)) (by rw [← hv.2]; exact hs.2) r F hr hF hr0 hradial
  have hfun : (fun j : Fin 1 => et (surfaceBoundaryBasis j)) = fun _ => et (surfaceBoundaryBasis 0) := by
    funext j
    fin_cases j
    rfl
  rw [hfun]
  exact hread

/-- A smooth unit loop agreeing locally with the normalized boundary trace
provides the angular reading; the radial factor is the actual norm. -/
theorem boundaryParametrization_normalized_angular_readout
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f)
    (Q : E₁ → ((𝓡∂ 2).boundary M)) (t : ℝ)
    (et : E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q (surfaceBoundaryCoordinate.symm t)))
    (hQ : HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) Q (surfaceBoundaryCoordinate.symm t)
      (et.toContinuousLinearMap.comp (NormedSpace.fromTangentSpace (surfaceBoundaryCoordinate.symm t)).toContinuousLinearMap))
    (F : ℝ → Circle) (hF : DifferentiableAt ℝ (fun u => (F u : ℂ)) t)
    (hzero : f (Q (surfaceBoundaryCoordinate.symm t)) ≠ 0)
    (hFval : ∀ᶠ u in 𝓝 t, (F u : ℂ) = f (Q (surfaceBoundaryCoordinate.symm u)) /
      ‖f (Q (surfaceBoundaryCoordinate.symm u))‖) :
    boundaryRestriction (surfaceAngularForm f) (Q (surfaceBoundaryCoordinate.symm t))
      (fun j => et (surfaceBoundaryBasis j)) =
      planarAngularForm (F t) (fun _ => deriv (fun u => (F u : ℂ)) t) := by
  let c : ℝ → ℂ := fun u => f (Q (surfaceBoundaryCoordinate.symm u))
  have hv := boundaryParametrization_real_velocity Q t et hQ
  have hs := boundaryCurve_surface_velocity (fun u => Q (surfaceBoundaryCoordinate.symm u)) t hv.1
  have hc : DifferentiableAt ℝ c t := (((hf _).mdifferentiableAt (by norm_num)).comp t hs.1).differentiableAt
  have hr : DifferentiableAt ℝ (fun u => ‖c u‖) t := by
    have hnC : ContDiffAt ℝ 1 (fun z : ℂ => ‖z‖) (c t) := contDiffAt_id.norm ℝ hzero
    have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) (c t) := hnC.differentiableAt (by norm_num)
    exact hn.comp t hc
  have hn : ∀ᶠ u in 𝓝 t, c u ≠ 0 := by
    have hn' : ∀ᶠ z : ℂ in 𝓝 (c t), z ≠ 0 :=
      isOpen_ne.mem_nhds hzero
    exact hc.continuousAt.tendsto.eventually hn' 
  have hradial : ∀ᶠ u in 𝓝 t, c u = ((‖c u‖ : ℝ) : ℂ) * (F u : ℂ) := by
    filter_upwards [hn, hFval] with u hu hFu
    rw [hFu]
    change c u = ((‖c u‖ : ℝ) : ℂ) * (c u / ((‖c u‖ : ℝ) : ℂ))
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)]
  exact boundaryParametrization_radial_angular_readout f hf Q t et hQ
    (fun u => ‖c u‖) F hr hF (norm_ne_zero_iff.mpr hzero) hradial

#print axioms boundaryParametrization_normalized_angular_readout
#print axioms boundaryParametrization_radial_angular_readout
#print axioms boundaryParametrization_real_velocity
#print axioms surfaceBoundaryCoordinate_symm_one
#print axioms boundaryCurve_surface_velocity
#print axioms boundaryAngular_readout_of_radial_curve
end PLaplaceGenus
