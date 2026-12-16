import WolffConformalOriginalRead
import SurfaceNoncriticalFluxSmooth

noncomputable section

set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix Matrix.Norms.Elementwise

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]

/-- The conformal developing input yields a smooth noncritical trace of
the weighted variational problem, with a uniform metric length bound
on the original closed chart cores. -/
theorem Data.exists_variational_noncriticalConformalTrace_of_signedCarrier
    (d : Data M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (σ logFactor : U → ℝ) (hσ : ContMDiff IA IR ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (hSol : d.SignedCarrierSolution p.toReal U κ (fun y => σ y * Real.exp ((2-p.toReal) * logFactor y)))
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (hg : ∀ i, ContDiffOn ℝ ∞ (g.coeff i) (c i).domain)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    let σM := σ ∘ jU
    (∀ i q, q ∈ (c i).domain → 0 < (surfaceDevelopingJacobian K (c i) q).det) →
    (∀ i q, q ∈ (c i).domain →
      let P₀ := surfaceDevelopingJacobian K (c i) q
      g.coeff i q = Real.exp (2 * logFactor (jU ((c i).coordinates.symm q))) • (P₀ᵀ * P₀)) →
    let a := toSobolevChartFamily c hc ho
    let part := surfaceWeightedPartition c hc ho g σM ρ hρ
    let T : a.compatibleSubmodule hpTop →L[ℝ] BoundaryTraceSpace (p := p) c hc :=
      surfaceBoundaryTraceL c hc ho hp hpTop
    let bulk (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set E),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.val i) x
    ∃ (f : M → ℝ) (u : a.compatibleSubmodule hpTop), ContMDiff HS IR ∞ f ∧
      (∀ x, mfderiv HS IR f x ≠ 0) ∧
      (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[a.chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ q ∂a.chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceChartCovector f (c i) q) ∧
      (∀ w : a.compatibleSubmodule hpTop, T w = T u → bulk u ≤ bulk w) ∧
      (∀ w : a.compatibleSubmodule hpTop, T w = 0 → a.metricFluxIntegral part.metric part.weighted u.val w.val = 0) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ i q, q ∈ (c i).coordinateClosure →
        m ≤ Real.sqrt (lengthSq (g.coeff i q) (surfaceChartCovector f (c i) q)) := by
  intro jU K σM hP hG a part T bulk
  have hpR : 1 < p.toReal := by simpa only [ENNReal.toReal_one] using
    (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp
  obtain ⟨f,hf,hdf,hDiv⟩ :=
    d.exists_noncritical_originalConformalRead_of_signedCarrier hpR U hU κ hκ σ logFactor hSol c hc g hP hG
  have hj : ContMDiff HS IA ∞ jU :=
    fun x => ((ContMDiffAt.subtypeVal_comp_iff U jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hσM : ContMDiff HS IR ∞ σM := hσ.comp hj
  have hσMpos (x : M) : 0 < σM x := hσpos (jU x)
  have hDiff (i : ι) :=
    (contDiffOn_weightedSurfaceChartFlux_of_noncritical c hc hpR g hg σM hσM hσMpos f hf hdf i).differentiableOn
      one_ne_zero
  obtain ⟨u,hu,hDu,hMin,hWeak,hFloor⟩ :=
    exists_noncriticalTraceSeed_of_strong c hc ho hCover hp hpTop g σM hσM.continuous hσMpos ρ hρ
      f hf hdf hDiff hDiv
  exact ⟨f,u,hf,hdf,hu,hDu,hMin,hWeak,hFloor⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_variational_noncriticalConformalTrace_of_signedCarrier
