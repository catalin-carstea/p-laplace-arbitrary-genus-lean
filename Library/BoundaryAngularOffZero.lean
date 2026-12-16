import SurfaceBoundaryIndexSumOffZero
import BoundaryAngularRadialReadout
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
theorem boundaryParametrization_radial_angular_readout_at
    (f : M → ℂ) (Q : E₁ → ((𝓡∂ 2).boundary M)) (t : ℝ)
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f (Q (surfaceBoundaryCoordinate.symm t)))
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
  have hread := boundaryAngular_readout_of_radial_curve (hf.mdifferentiableAt (by norm_num))
    hs.1 (et (surfaceBoundaryBasis 0)) (by rw [← hv.2]; exact hs.2) r F hr hF hr0 hradial
  have hfun : (fun j : Fin 1 => et (surfaceBoundaryBasis j)) = fun _ => et (surfaceBoundaryBasis 0) := by
    funext j
    fin_cases j
    rfl
  rw [hfun]
  exact hread

theorem boundaryParametrization_normalized_angular_readout_at
    (f : M → ℂ) (Q : E₁ → ((𝓡∂ 2).boundary M)) (t : ℝ)
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f (Q (surfaceBoundaryCoordinate.symm t)))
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
  have hc : DifferentiableAt ℝ c t := ((hf.mdifferentiableAt (by norm_num)).comp t hs.1).differentiableAt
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
  exact boundaryParametrization_radial_angular_readout_at f Q t hf et hQ
    (fun u => ‖c u‖) F hr hF (norm_ne_zero_iff.mpr hzero) hradial

#print axioms boundaryParametrization_normalized_angular_readout_at
end PLaplaceGenus
