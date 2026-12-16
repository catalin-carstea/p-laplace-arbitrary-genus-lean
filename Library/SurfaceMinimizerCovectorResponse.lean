import SurfacePatchSecondVariation
import SurfaceC1SingularAdmissible

noncomputable section

open Filter MeasureTheory Set Matrix TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "a" => toSobolevChartFamily c hc horient

/-- A global C¹ representative of the actual weak section supplies its
continuous covector on every closed chart core. -/
theorem weakSection_closedChartCovectors (hpTop : p ≠ ⊤)
    (u : (a).compatibleSubmodule (p := p) hpTop) {F : M → ℝ}
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F)
    (hvalue : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm) :
    ∀ i, ContinuousOn (surfaceChartCovector F (c i)) (c i).coordinateClosure ∧
      ∀ᵐ x ∂(a).chartMeasure i,
        WithLp.ofLp (W1p.gradient (u.1 i) x) = surfaceChartCovector F (c i) x :=
  fun i => ⟨surfaceChartCovector_continuousOn_c1 F hF (c i) (hc i),
    gradient_contMDiffOneAtlasSection_ae c hc horient hpTop hF u hvalue i⟩

/-- Noncriticality of the representative on a patch is preserved in the
closed chart core wherever the inverse chart lands in the patch. -/
theorem surfaceChartCovector_ne_zero_at
    (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (F : M → ℝ) {q : ChartPlane} (hq : q ∈ d.coordinateClosure)
    (hF : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F (d.coordinates.symm q) ≠ 0) :
    surfaceChartCovector F d q ≠ 0 := by
  have htarget : (𝓡∂ 2).symm q ∈ d.chart.target := by
    obtain ⟨x, hx, rfl⟩ := hq
    have hx' := d.compact_closure_source.2 hx
    have ht := d.coordinates.map_source (show x ∈ d.coordinates.source by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hx')
    exact ((d.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1
  have hs : Function.Surjective (intrinsicInverseChartDeriv d ((𝓡∂ 2).symm q)) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡∂ 2) hd).symm.mfderiv_surjective htarget
  intro hzero
  have hD : surfaceChartDifferential F d q = 0 := by
    have heq : (surfaceChartDifferential F d q).toLinearMap = (0 : ChartPlane →ₗ[ℝ] ℝ) := by
      apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
      intro i
      exact congrFun hzero i
    ext v
    exact LinearMap.congr_fun heq v
  apply hF
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F (d.chart.symm ((𝓡∂ 2).symm q)) = 0
  ext v
  obtain ⟨w, rfl⟩ := hs v
  exact congrFun (congrArg DFunLike.coe hD) w

end PLaplaceGenus

#print axioms PLaplaceGenus.weakSection_closedChartCovectors
#print axioms PLaplaceGenus.surfaceChartCovector_ne_zero_at
