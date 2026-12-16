import SurfaceAngularChartReadout
import AngularBoundaryEuclidean
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter TauCeti MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M
local instance : CompactSpace ((𝓡∂ 2).boundary M) := (isCompact_iff_compactSpace.mp ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact)

/-- The boundary winding sum equals the actual signed chart integrals of the
localized angular-form derivatives, under an explicitly oriented boundary
parametrization and its pointwise angular reading. -/
theorem surfaceAngular_boundary_winding_eq_chart_sum
    {κ ι : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f)
    {W : Set M} (hW : IsOpen W) (hzeros : {x | f x = 0} ⊆ W)
    (hWboundary : Disjoint W ((𝓡∂ 2).boundary M))
    (s : Finset ι) (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (hWV : closure W ⊆ ⋃ i ∈ s, V i)
    (center : ι → M) (hchart : ∀ i ∈ s, V i ⊆ (extChartAt (𝓡∂ 2) (center i)).source)
    (Q : κ → E₁ → ((𝓡∂ 2).boundary M)) {Z : Set ((𝓡∂ 2).boundary M)} (hZ : Z.Finite)
    (himage : (⋃ i, Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1)) = Zᶜ)
    (hQdisj : Pairwise (fun i j => Disjoint (Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
      (Q j '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))))
    (hinj : ∀ i, InjOn (Q i) (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
    (e : ∀ i t, E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q i t))
    (hd : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Q i) t
      ((e i t).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace t).toContinuousLinearMap))
    (ho : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1,
      Orientation.map (Fin 1) (e i t).toLinearEquiv surfaceBoundaryBasis.orientation = lb.orientationAt (Q i t))
    (F : κ → ℝ → Circle) (hF : ∀ i, ContDiff ℝ 1 (fun t => (F i t : ℂ)))
    (z : κ → Circle) (γ : ∀ i, Path (z i) (z i))
    (hγ : ∀ i (t : ↥unitInterval), γ i t = F i t)
    (hread : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1,
      boundaryRestriction (surfaceAngularForm f) (Q i t) (fun j => e i t (surfaceBoundaryBasis j)) =
        planarAngularForm (F i (surfaceBoundaryCoordinate t))
          (fun _ => deriv (fun u => (F i u : ℂ)) (surfaceBoundaryCoordinate t))) :
    ∃ (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
      (β : ι → RoughForm (𝓡∂ 2) M ℝ 2), o = Manifold.Orientation.mk l ∧
      (∀ i ∈ s, IntegrableTopForm (β i)) ∧
      (∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i) ∧
      (2 * Real.pi) * ∑ i, (circleWinding (γ i) : ℝ) = ∑ i ∈ s, l.chartIntegral (β i) (center i) := by
  have hφ := surfaceAngularForm_boundary_integrable f hf hW hzeros hWboundary
  have hwind := euclidean_boundary_integral_eq_sum_windings lb (boundaryRestriction (surfaceAngularForm f)) hφ
    Q hZ himage hQdisj hinj e hd ho F hF z γ hγ hread
  rw [← hlb] at hwind
  obtain ⟨l, β, hl, hβ, hβs, hsum⟩ := surfaceAngularForm_excision_chart_sum o f hf hW hzeros
    hWboundary s V hV hdisj hWV center hchart
  exact ⟨l, β, hl, hβ, hβs, hwind.symm.trans hsum⟩

#print axioms surfaceAngular_boundary_winding_eq_chart_sum
end PLaplaceGenus
