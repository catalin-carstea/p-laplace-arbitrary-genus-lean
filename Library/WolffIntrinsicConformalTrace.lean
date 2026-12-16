import WolffSolveSignedCarrierCaller
import WolffConformalTrace
import SurfaceHolderApproximationGeometry
import SurfaceIntrinsicConformalGram
import SurfaceSmoothIntrinsicMetricRead

noncomputable section

set_option cleanup.letToHave false

set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Bundle Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix Matrix.Norms.Elementwise

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)] [ConnectedSpace M] [Fintype ι]

/-- A smooth conformal developing phase gives a noncritical variational
solution for the original intrinsic metric. -/
theorem Data.exists_intrinsicConformalTrace
    (d : Data M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (weight logFactor : U → ℝ) (hweight : ContMDiff IA IR ∞ weight) (hweightpos : ∀ x, 0 < weight x)
    (hlogFactor : ContMDiff IA IR ∞ logFactor)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    let weightM := weight ∘ jU
    (∀ i q, q ∈ (c i).domain → 0 < (surfaceDevelopingJacobian K (c i) q).det) →
    (∀ x (v w : TangentSpace HS x), gM.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * logFactor (jU x)) * @inner ℝ E _ (mfderiv HS IA K x v) (mfderiv HS IA K x w)) →
    let g := SurfaceMetricInCharts.ofIntrinsic c hc gM.toContinuousRiemannianMetric
    let a := toSobolevChartFamily c hc ho
    let part := surfaceWeightedPartition c hc ho g weightM ρ hρ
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
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp
  let γ (y : U) := weight y * Real.exp ((2 - p.toReal) * logFactor y)
  have hγ : ContMDiff IA IR ∞ γ :=
    hweight.mul (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hlogFactor))
  have hγpos (y : U) : 0 < γ y := mul_pos (hweightpos y) (Real.exp_pos _)
  have hSol : d.SignedCarrierSolution p.toReal U κ γ :=
    d.exists_solveSignedCarrier hpR U hU κ hκ hImm γ hγ hγpos
  intro jU K weightM hP hMetric g a part T bulk
  have hj : ContMDiff HS IA ∞ jU :=
    fun x => ((ContMDiffAt.subtypeVal_comp_iff U jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hSmooth (i : ι) : ContDiffOn ℝ ∞ (g.coeff i) (c i).domain :=
    (contDiffOn_intrinsicChartPlaneMetric_of_smooth gM (c i) (hc i)).mono
      (((c i).domain_subset_coordinateClosure (hc i)).trans (c i).coordinateClosure_subset_extendedTarget)
  have hChart (i : ι) (q : E) (_ : q ∈ (c i).domain) :
      let P := surfaceDevelopingJacobian K (c i) q
      g.coeff i q = Real.exp (2 * logFactor (jU ((c i).coordinates.symm q))) • (Pᵀ * P) :=
    intrinsicChartPlaneMetric_eq_conformal_developingGram gM.toContinuousRiemannianMetric
      K (hκ.comp hj) (logFactor ∘ jU) hMetric (c i) q
  exact d.exists_variational_noncriticalConformalTrace_of_signedCarrier hp hpTop
    U hU κ hκ weight logFactor hweight hweightpos hSol c hc ho hCover g hSmooth ρ hρ hP hChart

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_intrinsicConformalTrace
