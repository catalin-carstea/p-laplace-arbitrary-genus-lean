import SurfacePiola
import SurfaceSmoothGradients
import SurfaceJetsFromSmooth
import WeightedChartPFluxRegularity

noncomputable section

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual flux of a smooth noncritical potential is differentiable
on each open chart domain. -/
theorem contDiffOn_weightedSurfaceChartFlux_of_noncritical
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    {p : ℝ} (hp : 1 < p)
    (g : SurfaceMetricInCharts c) (hg : ∀ i, ContDiffOn ℝ ∞ (g.coeff i) (c i).domain)
    (σ : M → ℝ) (hσ : ContMDiff HS IR ∞ σ) (hPos : ∀ x, 0 < σ x)
    (f : M → ℝ) (hf : ContMDiff HS IR ∞ f) (hNZ : ∀ x, mfderiv HS IR f x ≠ 0) (i : ι) :
    ContDiffOn ℝ 1 (weightedSurfaceChartFlux c p g σ (surfaceChartCovector f ∘ c) i) (c i).domain := by
  let u := f ∘ (c i).coordinates.symm
  let w := σ ∘ (c i).coordinates.symm
  let A (q : E) := weightedPChartMatrix p (w q) (g.coeff i q)
  have hcD : ((c i).domain : Set E) ⊆ (c i).coordinateClosure :=
    (c i).domain_subset_coordinateClosure (hc i)
  have hu : ContDiffOn ℝ 2 u (c i).domain :=
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf i).mono hcD).of_le (by simp)
  have hw : ContDiffOn ℝ ∞ w (c i).domain :=
    (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσ i).mono hcD
  have hv (q : E) (hq : q ∈ (c i).domain) : chartDifferential u q = surfaceChartCovector f (c i) q := by
    funext j
    exact congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 2) ℝ j))
      ((c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hf hq)
  have hAPos (q : E) (hq : q ∈ (c i).domain) : (A q).PosDef :=
    weightedPChartMatrix_posDef p (hPos ((c i).coordinates.symm q)) (g.posDef i q (hcD hq))
  have hA : ContDiffOn ℝ ∞ A (c i).domain :=
    contDiffOn_weightedPChartMatrix hw (fun q _ => hPos ((c i).coordinates.symm q)) (hg i)
      (fun q hq => g.posDef i q (hcD hq))
  have hpFlux := contDiffOn_pChartFlux_chartDifferential (p := p) (c i).domain.isOpen
    (hA.of_le (by simp)) hAPos hu
    (fun q hq => (hv q hq).symm ▸ surfaceChartCovector_ne_zero f hNZ (c i) (hc i) (hcD hq))
  apply hpFlux.congr
  intro q hq
  change WithLp.toLp 2 (w q • fluxVector p (g.coeff i q) (surfaceChartCovector f (c i) q)) =
    WithLp.toLp 2 (pChartFlux p (A q) (chartDifferential u q))
  rw [hv q hq]
  apply congrArg (WithLp.toLp 2)
  exact (pChartFlux_weightedPChartMatrix hp (hPos ((c i).coordinates.symm q))
    (g.posDef i q (hcD hq)) (surfaceChartCovector f (c i) q)).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_weightedSurfaceChartFlux_of_noncritical
