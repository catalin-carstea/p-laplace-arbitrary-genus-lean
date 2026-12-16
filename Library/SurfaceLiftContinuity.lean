import SurfaceTraceDirichlet
import SurfaceFluxPartition
import FiniteLpEmbedding
import ReducedEnergyLiftContinuity

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
open scoped Classical
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

omit [CompactSpace M] in
include hinner root hroot in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero-trace Sobolev norm is controlled by the chart gradient norms. -/
theorem exists_poincare_of_surfaceTrace_zero :
    ∃ C : ℝ≥0, ∀ u : V, T u = 0 →
      ‖u‖ ≤ (C : ℝ) * ‖(fun i => W1p.gradient (u.1 i) : ∀ i, (a).ChartLp p i)‖ := by
  let boundary := (c root).chartTraceWindowL hp hpTop
  have hconst : let := SobolevChartFamily.isFiniteMeasure_restrict_chart (c root).bounded_domain
      boundary (W1p.const 1) ≠ 0 := by
    let := SobolevChartFamily.isFiniteMeasure_restrict_chart (c root).bounded_domain
    apply (c root).innerBoundaryWindow_lp_ne_zero_of_ae_eq_one hroot
    exact ((c root).coe_chartTraceWindowL_ae hp hpTop (W1p.const 1)).trans
      ((c root).chartFractionalTraceL_const_ae hp hpTop)
  have houter : (⋃ i, (c i).source) = univ :=
    Subset.antisymm (subset_univ _) (hinner ▸ iUnion_mono fun i => (c i).innerSource_subset_source)
  obtain ⟨hdom, hpaths⟩ := toSobolevChartFamily_poincareGeometry c hc horient houter root
  obtain ⟨C, hC⟩ := (a).exists_poincare_of_bounded_convex hpTop
    (fun i j => volume ((a).overlapSource i j : Set ChartPlane) ≠ 0) root hpaths
    (fun i => (hdom i).1) (fun i => (hdom i).2.1) (fun i => (hdom i).2.2)
    (fun _ _ h => h) boundary hconst
  refine ⟨C, fun u hu => hC u.1 u.2 ?_⟩
  have hb := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop u root
  change (boundaryTraceCoordinatesL (p := p) c hc (T u) root : ℝ → ℝ) =ᵐ[_] _ at hb
  rw [hu, map_zero, Pi.zero_apply] at hb
  exact Lp.ext (((c root).coe_chartTraceWindowL_ae hp hpTop (u.1 root)).trans hb.symm)

include hinner root hroot in
set_option maxHeartbeats 4300000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The minimizing lift for the actual surface trace is continuous in the
Sobolev norm. The energy uses one fixed subordinate partition for all data. -/
theorem exists_continuous_surfaceEnergy_minimizer
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E (u : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) x
    ∃ u : X → V, Continuous u ∧ (∀ f, T (u f) = f) ∧
      ∀ f v, T v = f → E (u f) ≤ E v := by
  intro part E
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpos := ENNReal.toReal_pos hp₀ hpTop
  have hnonneg (x : M) := (hσpos x).le
  let energy (θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (v : V) :=
    ∑ i, ∫ x in ((a).domain i : Set ChartPlane), (θ i ((c i).coordinates.symm x) *
      σ ((c i).coordinates.symm x)) * SobolevChartFamily.chartEnergyDensity (g.coeff i) (v.1 i) x
  have hex (f : X) : ∃ u : V, T u = f ∧ ∀ v, T v = f → E u ≤ E v := by
    obtain ⟨θ, hθ, u, ⟨hTu, hmin⟩, _⟩ :=
      existsUnique_surfaceEnergy_traceFiber hp hpTop c hc horient hinner g σ hσ hσpos root hroot f
    have heq (v : V) : E v = energy θ v :=
      surface_energy_partition_independent_of_continuous c hc horient hp hpTop
        g σ hσ hnonneg ρ θ hρ hθ v
    exact ⟨u, hTu, fun v hv => (heq u).trans_le ((hmin v hv).trans_eq (heq v).symm)⟩
  choose u hu hmin using hex
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  obtain ⟨fields, hG, hw, hfields⟩ :=
    exists_surfaceGradientFields_ae c hc horient p.toReal hpos g σ hσ hnonneg ρ hρ
  obtain ⟨K, hK, hKpos, hKmem⟩ :=
    compact_surface_coefficients c hc g.coeff g.continuousOn g.posDef σ hσ hσpos
  have hcoeff (i : ι) : ∀ᵐ x ∂(a).chartMeasure i, (part.original i x, part.metric i x) ∈ K := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact hKmem i x hx
  obtain ⟨L, hL⟩ := (a).exists_partition_coercivity hpTop part hK hKpos hcoeff
  obtain ⟨C, hC⟩ := exists_poincare_of_surfaceTrace_zero hp hpTop c hc horient hinner root hroot
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let assemble := FiniteLpEmbedding.assemble (E := ChartPlane) (p := p) (a).chartMeasure hpos
  let D : V →L[ℝ] (∀ i, (a).ChartLp p i) := (a).transformedGradient fields |>.comp
    ((a).compatibleSubmodule hpTop).subtypeL
  let A := assemble.comp D
  let : UniformConvexSpace
      (Lp ChartPlane p (FiniteLpEmbedding.chartSum (a).chartMeasure)) :=
    MeasureTheory.Lp.uniformConvexSpace hp hpTop
  have hE (v : V) : E v = ‖A v‖ ^ p.toReal / p.toReal := by
    change E v = ‖assemble ((a).transformedGradient fields v.1)‖ ^ p.toReal / p.toReal
    rw [FiniteLpEmbedding.assemble_energy hpos, ← (a).fieldEnergy_eq_gradient hp₀ hpTop]
    rw [(a).fieldEnergy_eq_metricEnergy hp₀ hpTop fields v.1 part.metric part.weighted hG hw hfields]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => (mul_div_assoc _ _ _).symm)
  refine ⟨u, ?_, hu, hmin⟩
  apply continuous_minimal_lift hR A hu
  · intro f v hv
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpos).mp
    apply (div_le_div_iff_of_pos_right hpos).mp
    rw [← hE (u f), ← hE v]
    exact hmin f v hv
  · intro v hv
    let k : ℝ := ((L : ℝ) * (Fintype.card ι : ℝ) / p.toReal) ^ p.toReal⁻¹
    have hk : 0 ≤ k := Real.rpow_nonneg (div_nonneg (by positivity) hpos.le) _
    calc
      ‖v‖ ≤ (C : ℝ) * ‖(fun i => W1p.gradient (v.1 i) : ∀ i, (a).ChartLp p i)‖ := hC v hv
      _ ≤ (C : ℝ) * (k * ‖D v‖) :=
        mul_le_mul_of_nonneg_left ((a).raw_gradient_le_transformed hpTop part fields
          hG hw hfields L hL v.1 v.2) C.coe_nonneg
      _ ≤ ((C : ℝ) * k) * ‖A v‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (FiniteLpEmbedding.norm_le_assemble_norm hpos (D v))
          (mul_nonneg C.coe_nonneg hk)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_poincare_of_surfaceTrace_zero
#print axioms PLaplaceGenus.exists_continuous_surfaceEnergy_minimizer
