import SurfaceStrongWeakResidual
import SurfaceSmoothTraceValues

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Matrix TauCeti TopologicalSpace
open scoped NNReal ENNReal Manifold ContDiff BigOperators Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "a" => toSobolevChartFamily c hc horient

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
  {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hα : α ≤ 1) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "J" => SurfaceJets α c
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "part" => surfaceWeightedPartition c hc horient g σ ρ hρ
local notation "Φ" => SobolevChartFamily.metricFluxIntegral a (SobolevChartFamily.WeightedPartition.metric part)
  (SobolevChartFamily.WeightedPartition.weighted part)

include coeff hα hσ hσpos in
/-- A noncritical surface jet solving the strong residual equation induces
the weak Sobolev solution with the same global value, covectors, and boundary
trace readings. Compactly supported smooth interior tests suffice for the
weak equation, and density gives all zero-trace tests. -/
theorem exists_surfaceWeakSolution_of_surfaceJet
    (hcover : (⋃ i, (c i).innerSource) = univ) (z : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z i x ≠ 0)
    (hstrong : ∀ i x, x ∈ (c i).domain →
      normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p.toReal g σ (surfaceJetCovector c z)) i x = 0) :
    ∃ (f : M → ℝ) (u : U), Continuous f ∧
      (∀ i (x : (c i).coordinateClosure),
        f ((c i).coordinates.symm x) = surfaceJetChartValue c z i x) ∧
      (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ q ∂(a).chartMeasure i,
        WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceJetCovector c z i q) ∧
      (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
        (boundaryTraceCoordinatesL (p := p) c hc (T u) i : ℝ → ℝ) y =
          f ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
      ∀ w : U, T w = 0 → Φ u.val w.val = 0 := by
  obtain ⟨f, u, hf, hread, hu, hgrad⟩ := exists_surfaceSobolev_of_jet c hc horient hpTop hcover z
  refine ⟨f, u, hf, hread, hu, hgrad,
    fun i => surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop u hf hu i, ?_⟩
  have hJ (i : ι) : DifferentiableOn ℝ
      (weightedSurfaceChartFlux c p.toReal g σ (surfaceJetCovector c z) i) (c i).domain := by
    intro x hx
    let q : (c i).coordinateClosure := ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩
    have hq' := (g.posDef i x q.2).inv.dotProduct_mulVec_pos (hnc i q)
    have hq : 0 < jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z q := by
      rw [surfaceJetQ_eq_lengthSq c hc coeff hα]
      exact hq'
    exact (surfaceWeightedFlux_local_residual c hc coeff hα (p := p.toReal) z i q hx hq).1.differentiableWithinAt
  have hdiv i x (hx : x ∈ (c i).domain) :
      coordinateDivergence (weightedSurfaceChartFlux c p.toReal g σ (surfaceJetCovector c z) i) x = 0 := by
    have hpos := Real.sqrt_pos.2 ((reference.posDef i x ((c i).domain_subset_coordinateClosure (hc i) hx)).det_pos)
    have hrs := hstrong i x hx
    unfold normalizedChartResidual at hrs
    exact (div_eq_zero_iff.mp hrs).resolve_right hpos.ne'
  exact surfaceWeak_of_coordinateDivergence c hc horient hp hpTop g σ hσ hσpos ρ hρ
    hcover u (surfaceJetCovector c z) hgrad hJ hdiv

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceWeakSolution_of_surfaceJet
