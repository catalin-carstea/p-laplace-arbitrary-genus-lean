import SurfaceAngularSmooth
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter TauCeti MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Stokes excision, with each localized term read in its actual chart and
with the orientation sign encoded by the orientation lift. -/
theorem surfaceAngularForm_excision_chart_sum
    {κ : Type*} (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f)
    {W : Set M} (hW : IsOpen W) (hzeros : {x | f x = 0} ⊆ W)
    (hWboundary : Disjoint W ((𝓡∂ 2).boundary M))
    (s : Finset κ) (V : κ → Set M) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (hWV : closure W ⊆ ⋃ i ∈ s, V i)
    (center : κ → M) (hchart : ∀ i ∈ s, V i ⊆ (extChartAt (𝓡∂ 2) (center i)).source) :
    ∃ (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
      (β : κ → RoughForm (𝓡∂ 2) M ℝ 2), o = Manifold.Orientation.mk l ∧
      (∀ i ∈ s, IntegrableTopForm (β i)) ∧
      (∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i) ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction (surfaceAngularForm f)) =
        ∑ i ∈ s, l.chartIntegral (β i) (center i) := by
  obtain ⟨l, hl⟩ := o.exists_lift
  obtain ⟨β, hβ, hβs, hsum⟩ := surfaceAngularForm_excision_boundary_sum o f hf hW hzeros
    hWboundary s V hV hdisj hWV
  refine ⟨l, β, hl.symm, hβ, hβs, ?_⟩
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hl]
  exact integralTopForm_eq_chartIntegral l (β i) (hβ i hi) (center i) ((hβs i hi).trans (hchart i hi))

#print axioms surfaceAngularForm_excision_chart_sum
end PLaplaceGenus
