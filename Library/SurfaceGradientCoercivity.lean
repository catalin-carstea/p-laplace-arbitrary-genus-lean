import FiniteLpTraceKernel
import SurfaceLiftContinuity

open MeasureTheory NormedSpace Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- The partition-transformed gradient controls the Sobolev norm
of compatible zero-trace sections. -/
theorem exists_surface_transformedGradient_zeroTrace_bound
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (part : (a).WeightedPartition) (fields : (a).GradientFields)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hpositive : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef)
    (hcoeff : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, (part.original i x, part.metric i x) ∈ K)
    (hw : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, 0 ≤ part.weighted i x)
    (hfields : ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (part.weighted i x) (part.metric i x)) :
    ∃ C : ℝ≥0, ∀ v : V, T v = 0 →
      ‖v‖ ≤ (C : ℝ) * ‖(a).transformedGradient fields v.val‖ := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  have hmetric (i : ι) : ∀ᵐ x ∂(a).chartMeasure i, (part.metric i x).PosDef :=
    (hcoeff i).mono fun _ hx => (hpositive _ hx).2
  obtain ⟨B, hB⟩ := (a).exists_partition_coercivity (p := p) hpTop part hK hpositive hcoeff
  obtain ⟨P, hP⟩ := exists_poincare_of_surfaceTrace_zero hp hpTop c hc horient hinner root hroot
  let C : ℝ := ((B : ℝ) * (Fintype.card ι : ℝ) / p.toReal) ^ p.toReal⁻¹
  have hC : 0 ≤ C := Real.rpow_nonneg (div_nonneg (by positivity) hpos.le) _
  refine ⟨P * C.toNNReal, fun v hv => ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hC, mul_assoc]
  have hraw : ‖(fun i => W1p.gradient (v.val i) : ∀ i, (a).ChartLp p i)‖ ≤
      C * ‖(a).transformedGradient fields v.val‖ :=
    (a).raw_gradient_le_transformed (p := p) hpTop part fields hmetric hw hfields B hB v.val v.property
  exact (hP v hv).trans (mul_le_mul_of_nonneg_left hraw P.coe_nonneg)

omit [PreconnectedSpace M] in
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem surface_traceKer_reflexive_of_transformedGradient_bound
    (fields : (a).GradientFields) {C : ℝ≥0}
    (hC : ∀ v : V, T v = 0 → ‖v‖ ≤ (C : ℝ) * ‖(a).transformedGradient fields v.val‖) :
    Function.Surjective (inclusionInDoubleDual ℝ (T).ker) := by
  let : CompleteSpace V := (a).completeSpace_compatibleSubmodule hpTop
  let D : V →L[ℝ] ∀ i, (a).ChartLp p i :=
    ((a).transformedGradient fields).comp ((a).compatibleSubmodule hpTop).subtypeL
  have hD (v : V) (hv : T v = 0) : ‖v‖ ≤ (C : ℝ) * ‖D v‖ := hC v hv
  exact reflexive_traceKer_of_finiteLp_bound (E := ChartPlane)
    hp hpTop
    (a).chartMeasure T D hD


end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surface_transformedGradient_zeroTrace_bound
#print axioms PLaplaceGenus.surface_traceKer_reflexive_of_transformedGradient_bound
