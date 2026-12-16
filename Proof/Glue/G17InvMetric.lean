import Proof.Glue.G17InvSmooth

/-!
# G17InvMetric

Chart metric coefficients of `surfaceAtlasMetric`, transport of a smooth partition of unity and
equality of the bulk energies between two presentations.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace PLaplaceGenus.Invariance17
open RelativelyCompactSurfaceChart Transport17
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M ι : Type} [top : TopologicalSpace M] [T2Space M] [Fintype ι] {a b : ChartedSpace H M}
  [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a] [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs
/-! ## The chart metric coefficients and the partition -/

include ha hb in
theorem chartMetric_eq (hMax : Max(a) = Max(b))
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (c0 : RelativelyCompactSurfaceChart M) (x : ChartPlane) :
    (letI := a; letI := ha; intrinsicChartPlaneMetric g.toContinuousRiemannianMetric c0 x) =
      (letI := b; letI := hb; intrinsicChartPlaneMetric
        (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric c0 x) := by
  have h := mfderiv_symm_eq hMax (f := c0.chart.symm) (y := (𝓡∂ 2).symm x)
  funext i j
  simp only [intrinsicChartPlaneMetric, intrinsicChartMetric, intrinsicInverseChartDeriv]
  rw [h]
  rfl

include ha hb in
/-- A smooth partition of unity of `a`, read in the presentation `b`. -/
def transportPartition (hMax : Max(a) = Max(b)) {κ : Type}
    (ρ : letI := a; SmoothPartitionOfUnity κ HS M univ) :
    letI := b; SmoothPartitionOfUnity κ HS M univ :=
  letI := b
  { toFun := fun i => ⟨fun x => ρ i x,
      contMDiff_real_transfer hMax le_rfl (letI := a; (ρ i).contMDiff)⟩
    locallyFinite' := (letI := a; ρ.locallyFinite)
    nonneg' := fun i x => (letI := a; ρ.nonneg i x)
    sum_eq_one' := fun _ hx => (letI := a; ρ.sum_eq_one hx)
    sum_le_one' := fun x => (letI := a; ρ.sum_le_one x) }

theorem transportPartition_apply (hMax : Max(a) = Max(b)) {κ : Type}
    (ρ : letI := a; SmoothPartitionOfUnity κ HS M univ) (i : κ) (x : M) :
    (letI := b; transportPartition hMax ρ i x) = (letI := a; ρ i x) := rfl

theorem transportPartition_isSubordinate (hMax : Max(a) = Max(b)) {κ : Type}
    (ρ : letI := a; SmoothPartitionOfUnity κ HS M univ) (U : κ → Set M)
    (hρ : letI := a; ρ.IsSubordinate U) :
    letI := b; (transportPartition hMax ρ).IsSubordinate U :=
  fun i => (letI := a; hρ i)

theorem bulk_eq (hMax : Max(a) = Max(b))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (ρ : letI := a; SmoothPartitionOfUnity ι HS M univ)
    (hρ : letI := a; ρ.IsSubordinate (fun i => (c i).source))
    (hρ' : letI := b; (transportPartition hMax ρ).IsSubordinate (fun i => (c i).source))
    (u : ∀ i, W1p volume (c i).domain p)
    (hua : (letI := a; u ∈ (toSobolevChartFamily c hca horient).compatibleSubmodule hpTop))
    (hub : (letI := b; u ∈ (toSobolevChartFamily c hcb horient).compatibleSubmodule hpTop)) :
    (letI := a; letI := ha; surfaceBulk hpTop c hca horient
      (SurfaceMetricInCharts.ofIntrinsic c hca g.toContinuousRiemannianMetric) σ ρ hρ ⟨u, hua⟩) =
    (letI := b; letI := hb; surfaceBulk hpTop c hcb horient
      (SurfaceMetricInCharts.ofIntrinsic c hcb
        (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric) σ
      (transportPartition hMax ρ) hρ' ⟨u, hub⟩) := by
  have hco : ∀ i, (letI := a; letI := ha;
      intrinsicChartPlaneMetric g.toContinuousRiemannianMetric (c i)) =
      (letI := b; letI := hb; intrinsicChartPlaneMetric
        (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric (c i)) :=
    fun i => funext fun x => chartMetric_eq hMax g (c i) x
  change (∑ i, ∫ x in ((c i).domain : Set ChartPlane),
      ((letI := a; ρ i ((c i).coordinates.symm x)) * σ ((c i).coordinates.symm x)) *
        SobolevChartFamily.chartEnergyDensity (letI := a; letI := ha;
          intrinsicChartPlaneMetric g.toContinuousRiemannianMetric (c i)) (u i) x) =
    ∑ i, ∫ x in ((c i).domain : Set ChartPlane),
      ((letI := a; ρ i ((c i).coordinates.symm x)) * σ ((c i).coordinates.symm x)) *
        SobolevChartFamily.chartEnergyDensity (letI := b; letI := hb; intrinsicChartPlaneMetric
          (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric (c i)) (u i) x
  simp only [hco]


end PLaplaceGenus.Invariance17
