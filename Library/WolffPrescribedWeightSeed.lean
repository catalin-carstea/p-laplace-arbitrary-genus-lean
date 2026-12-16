import WolffIntrinsicConformalTrace
import SurfaceScalarExtensionSmooth

noncomputable section

set_option cleanup.letToHave false

set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 160000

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

/-- Extend the prescribed positive weight, then solve the same weighted problem at a smooth noncritical trace. -/
theorem Data.exists_noncriticalPrescribedWeightSeed
    (d : Data M) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (logFactor : U → ℝ) (hlogFactor : ContMDiff IA IR ∞ logFactor)
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let jU (x : M) : U := ⟨d.inclusion x,hU (mem_range_self x)⟩
    let K := κ ∘ jU
    (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (K ∘ (c i).coordinates.symm) q).det) →
    (∀ x (v w : TangentSpace HS x), gM.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * logFactor (jU x)) * @inner ℝ E _ (mfderiv HS IA K x v) (mfderiv HS IA K x w)) →
    let g := SurfaceMetricInCharts.ofIntrinsic c hc gM.toContinuousRiemannianMetric
    let a := toSobolevChartFamily c hc ho
    let part := surfaceWeightedPartition c hc ho g weight ρ hρ
    let T : a.compatibleSubmodule hpTop →L[ℝ] BoundaryTraceSpace (p := p) c hc :=
      surfaceBoundaryTraceL c hc ho hp hpTop
    let bulk (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set E),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.val i) x
    ∃ (u : a.compatibleSubmodule hpTop) (f : M → ℝ), ContMDiff HS IR ∞ f ∧
      (∀ x, mfderiv HS IR f x ≠ 0) ∧
      (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[a.chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      ∀ w : a.compatibleSubmodule hpTop, T w = T u → bulk u ≤ bulk w := by
  intro jU K hRef hMetric g a part T bulk
  have hj : ContMDiff HS IA ∞ jU := fun x =>
    ((ContMDiffAt.subtypeVal_comp_iff U jU x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hK : ContMDiff HS IA ∞ K := hκ.comp hj
  have hP (i : ι) (q : E) (hq : q ∈ (c i).domain) : 0 < (surfaceDevelopingJacobian K (c i) q).det := by
    rw [surfaceDevelopingJacobian_eq_fderiv K hK (c i) (hc i) hq,euclideanJacobian,LinearMap.det_toMatrix]
    exact hRef i q hq
  obtain ⟨σ,hσ,hσpos,hσread⟩ := d.exists_positive_smoothScalarExtension hWeight hPos
  let σU (y : U) := σ y.val
  have hσU : ContMDiff IA IR ∞ σU := hσ.comp contMDiff_subtype_val
  have hSame : σU ∘ jU = weight := funext hσread
  have trace := d.exists_intrinsicConformalTrace hp hpTop U hU κ hκ hImm
    σU logFactor hσU (fun y => hσpos y.val) hlogFactor c hc ho hCover gM ρ hρ hP hMetric
  obtain ⟨f,u,hf,hNZ,hRead,_,hMin,_,_⟩ := trace
  refine ⟨u,f,hf,hNZ,hRead,?_⟩
  intro w hw
  let Energy (σ : M → ℝ) (v : a.compatibleSubmodule hpTop) : ℝ :=
    let coefficient := surfaceWeightedPartition c hc ho g σ ρ hρ
    ∑ i, ∫ x in (a.domain i : Set E),
      coefficient.weighted i x * SobolevChartFamily.chartEnergyDensity (coefficient.metric i) (v.val i) x
  exact Eq.mp (congrArg (fun σ => Energy σ u ≤ Energy σ w) hSame) (hMin w hw)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_noncriticalPrescribedWeightSeed
