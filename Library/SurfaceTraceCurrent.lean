import SurfaceTraceDirichlet
import AtlasVariation
import BoundaryCurrent
import SurfaceZeroTrace

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus

private theorem fiberMin_iff_kernelMin
    {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
    (T : V →ₗ[ℝ] X) (E : V → ℝ) (u : V) :
    (∀ v, T v = T u → E u ≤ E v) ↔ ∀ w : T.ker, E u ≤ E (u + w.1) := by
  constructor
  · intro hm w
    exact hm (u + w.1) (by rw [map_add, show T w.1 = 0 from w.2, add_zero])
  · intro hm v hv
    have h : v - u ∈ T.ker := by
      change T (v - u) = 0
      rw [map_sub, hv, sub_self]
    have huv : u + (v - u) = v := by rw [add_comm u, sub_add_cancel]
    simpa only [huv] using hm ⟨v - u, h⟩

set_option maxHeartbeats 1650000 in
private theorem atlasTrace_minimal_iff_weak
    {ι X : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    (a : SobolevChartFamily ι) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (T : (a.compatibleSubmodule hpTop) →ₗ[ℝ] X)
    (fields : a.GradientFields) (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (G i x).PosDef)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ σ i x)
    (hF : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u : a.compatibleSubmodule hpTop) :
    (∀ v, T v = T u → a.fieldEnergy fields u.1 ≤ a.fieldEnergy fields v.1) ↔
      ∀ w, T w = 0 → a.metricFluxIntegral G σ u.1 w.1 = 0 := by
  let Z := T.ker
  have hv := a.minimal_iff_metricFluxIntegral_eq_zero hp hpTop fields G σ hG hw hF Z u (0 : Z)
  have hvar :
      (∀ w : Z, a.fieldEnergy fields u.1 ≤ a.fieldEnergy fields (u + w.1).1) ↔
      ∀ w : Z, a.metricFluxIntegral G σ u.1 w.1.1 = 0 := by
    simpa only [Submodule.coe_zero, add_zero] using hv
  let _ : AddCommGroup (a.compatibleSubmodule hpTop) :=
    @Submodule.addCommGroup ℝ _ _ (@Pi.addCommGroup ι _ fun _ => Submodule.addCommGroup _) _ _
  refine (fiberMin_iff_kernelMin T (fun v => a.fieldEnergy fields v.1) u).trans (hvar.trans ?_)
  exact ⟨fun h w hw₀ => h ⟨w, hw₀⟩, fun h w => h w.1 w.2⟩


section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
variable (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
variable (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))

open RelativelyCompactSurfaceChart

include hσ hσpos

set_option maxHeartbeats 950000 in
omit [Fact (1 ≤ p)] in
include hp hpTop in
private theorem exists_surfaceTraceFactors :
    let a := toSobolevChartFamily c hc horient
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    ∃ fields : a.GradientFields,
      (∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef) ∧
      (∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x) ∧
      ∀ i, ∀ᵐ x ∂a.chartMeasure i,
        fields.field i x = energyFactorCLM p.toReal (part.weighted i x) (part.metric i x) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  exact exists_surfaceGradientFields_ae c hc horient p.toReal (ENNReal.toReal_pos hp₀ hpTop)
    g σ hσ (fun x => (hσpos x).le) ρ hρ

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On a fiber of the surface trace, criticality against the trace kernel
is equivalent to minimality of the partition-weighted energy. -/
theorem surfaceTrace_minimal_iff_weak :
    let a := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E (u : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) x
    ∀ u : a.compatibleSubmodule hpTop,
      (∀ v, T v = T u → E u ≤ E v) ↔
        ∀ w : a.compatibleSubmodule hpTop, T w = 0 →
          a.metricFluxIntegral part.metric part.weighted u.1 w.1 = 0 := by
  intro a T part E u
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨fields, hG, hw, hF⟩ := exists_surfaceTraceFactors hp hpTop c hc horient g σ hσ hσpos ρ hρ
  have henergy (v : a.compatibleSubmodule hpTop) :
      a.fieldEnergy fields v.1 = E v := by
    rw [a.fieldEnergy_eq_metricEnergy hp₀ hpTop fields v.1 part.metric part.weighted hG hw hF]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => mul_div_assoc _ _ _
  have hiff := atlasTrace_minimal_iff_weak a hp hpTop T.toLinearMap fields
    part.metric part.weighted hG hw hF u
  constructor
  · intro hm
    apply hiff.mp
    intro v hv
    rw [henergy u, henergy v]
    exact hm v hv
  · intro hwk v hv
    rw [← henergy u, ← henergy v]
    exact hiff.mpr hwk v hv

variable [CompactSpace M]
variable (hinner : (⋃ i, (c i).innerSource) = univ)

include hinner

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The weak equation on a trace fiber can be tested on smooth compactly
supported interior sections. Continuity of the flux extends it to all
variations in the trace kernel. -/
theorem surfaceTrace_weak_iff_smoothInteriorTests :
    let a := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    ∀ u : a.compatibleSubmodule hpTop,
      (∀ w : a.compatibleSubmodule hpTop, T w = 0 →
        a.metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) ↔
      (∀ w : a.compatibleSubmodule hpTop, IsSmoothInteriorSection c hc horient hpTop w →
        a.metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) := by
  intro a T part u
  constructor
  · intro h w hw
    exact h w (surfaceBoundaryTraceL_eq_zero_of_isSmoothInteriorSection c hc horient hpTop hp hw)
  · intro h w hw
    obtain ⟨fields, hG, hwgt, hF⟩ := exists_surfaceTraceFactors hp hpTop c hc horient g σ hσ hσpos ρ hρ
    let flux := (a.fieldFluxL hp hpTop fields u.1).comp (a.compatibleSubmodule hpTop).subtypeL
    have hpair (z : a.compatibleSubmodule hpTop) :
        flux z = a.metricFluxIntegral part.metric part.weighted u.1 z.1 :=
      a.fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted hG hwgt hF u.1 z.1
    have hclosure : closure {z | IsSmoothInteriorSection c hc horient hpTop z} ⊆ flux.ker :=
      closure_minimal (fun z hz => (hpair z).trans (h z hz)) flux.isClosed_ker
    have hker : w ∈ T.ker := hw
    have htest : w ∈ closure {z | IsSmoothInteriorSection c hc horient hpTop z} :=
      ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hinner hp hpTop ▸ hker
    exact (hpair w).symm.trans (hclosure htest)

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The interior flux of a weak solution factors uniquely through the
surface trace. The pairing can be evaluated using any test lift. -/
theorem existsUnique_surfaceBoundaryCurrent_of_weak :
    let a := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    ∀ u : a.compatibleSubmodule hpTop,
      (∀ w : a.compatibleSubmodule hpTop, T w = 0 →
        a.metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) →
      ∃! Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ,
        ∀ w : a.compatibleSubmodule hpTop,
          Λ (T w) = a.metricFluxIntegral part.metric part.weighted u.1 w.1 := by
  intro a T part u hu
  obtain ⟨fields, hG, hw, hF⟩ := exists_surfaceTraceFactors hp hpTop c hc horient g σ hσ hσpos ρ hρ
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  let flux := (a.fieldFluxL hp hpTop fields u.1).comp (a.compatibleSubmodule hpTop).subtypeL
  have hpair (w : a.compatibleSubmodule hpTop) :
      flux w = a.metricFluxIntegral part.metric part.weighted u.1 w.1 :=
    a.fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted hG hw hF u.1 w.1
  have hflux : T.ker ≤ flux.ker := by
    intro w hw
    change flux w = 0
    have hw₀ : T w = 0 := hw
    exact (hpair w).trans (hu w hw₀)
  let V := a.compatibleSubmodule hpTop
  obtain ⟨Λ, hΛ, huniq⟩ :=
    @existsUnique_boundaryCurrent_of_rightInverse ↥V (BoundaryTraceSpace (p := p) c hc)
      V.addCommGroup V.module inferInstance inferInstance inferInstance inferInstance T R hR flux hflux
  refine ⟨Λ, fun w => ?_, fun L hL => huniq L ?_⟩
  · have h := congrArg (fun F : a.compatibleSubmodule hpTop →L[ℝ] ℝ => F w) hΛ
    exact h.trans (hpair w)
  · apply ContinuousLinearMap.ext
    intro w
    exact (hL w).trans (hpair w).symm

variable [PreconnectedSpace M]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Each prescribed boundary datum determines a unique weak solution in
the compatible atlas and a unique bounded linear boundary current at that
solution. The current is characterized by the metric flux on test lifts. -/
theorem existsUnique_surfaceWeakSolution_traceFiber
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (f : BoundaryTraceSpace (p := p) c hc) :
    let a := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ,
      ∃ hρ : ρ.IsSubordinate (fun i => (c i).source),
      let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∃! u : a.compatibleSubmodule hpTop,
        T u = f ∧
        (∀ w : a.compatibleSubmodule hpTop, T w = 0 →
          a.metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) ∧
        ∃! Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ,
          ∀ w : a.compatibleSubmodule hpTop,
            Λ (T w) = a.metricFluxIntegral part.metric part.weighted u.1 w.1 := by
  intro a T
  obtain ⟨ρ, hρ, u, ⟨hTu, hmin⟩, huniq⟩ :=
    existsUnique_surfaceEnergy_traceFiber hp hpTop c hc horient hinner g σ hσ hσpos root hroot f
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  let W (v : a.compatibleSubmodule hpTop) := ∀ w : a.compatibleSubmodule hpTop,
    T w = 0 → a.metricFluxIntegral part.metric part.weighted v.1 w.1 = 0
  let E (v : a.compatibleSubmodule hpTop) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
    part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x
  have hiff (v : a.compatibleSubmodule hpTop) :
      (∀ w, T w = T v → E v ≤ E w) ↔ W v :=
    surfaceTrace_minimal_iff_weak hp hpTop c hc horient g σ hσ hσpos ρ hρ v
  have hu : W u := (hiff u).mp (fun v hv => hmin v (hv.trans hTu))
  have huniq' (v : a.compatibleSubmodule hpTop) (hv₀ : T v = f) (hv : W v) : v = u := by
    have hvmin := (hiff v).mpr hv
    exact huniq v ⟨hv₀, fun w hw => hvmin w (hw.trans hv₀.symm)⟩
  refine ⟨ρ, hρ, u, ⟨hTu, hu, ?_⟩, ?_⟩
  · exact existsUnique_surfaceBoundaryCurrent_of_weak hp hpTop c hc horient g σ hσ hσpos
      ρ hρ hinner u hu
  · intro v hv
    exact huniq' v hv.1 hv.2.1

end

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceTrace_minimal_iff_weak

#print axioms PLaplaceGenus.existsUnique_surfaceWeakSolution_traceFiber

#print axioms PLaplaceGenus.surfaceTrace_weak_iff_smoothInteriorTests
