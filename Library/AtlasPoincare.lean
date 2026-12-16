import PartitionEnergy
import LocalPoincare
import ChartPoincare

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal

namespace PLaplaceGenus

namespace SobolevChartFamily

variable {ι : Type*} [Fintype ι] (atlas : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[instance_reducible]
private noncomputable def sectionsNorm :
    NormedAddCommGroup (atlas.Sections (p := p)) :=
  @Pi.normedAddCommGroup ι _ inferInstance (fun i =>
    (w1pSubmodule (volume : Measure ChartPlane) (atlas.domain i) p).toSubmodule.normedAddCommGroup)

attribute [local instance] sectionsNorm

theorem isFiniteMeasure_restrict_chart {A : Set ChartPlane} (hA : Bornology.IsBounded A) :
    IsFiniteMeasure ((volume : Measure ChartPlane).restrict A) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt hA.isCompact_closure.measure_lt_top

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000 in
/-- Poincaré on compatible representatives in a finite family of bounded
convex charts, with one continuous boundary normalization. Nonzero
overlaps along paths from the anchored chart propagate the control of
constants to all charts. -/
theorem exists_poincare_of_bounded_convex {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hp_top : p ≠ ∞) (adj : ι → ι → Prop) (root : ι)
    (connected : ∀ i, Relation.ReflTransGen adj root i)
    (hconv : ∀ i, Convex ℝ (atlas.domain i : Set ChartPlane))
    (hb : ∀ i, Bornology.IsBounded (atlas.domain i : Set ChartPlane))
    (hvol : ∀ i, (volume : Measure ChartPlane) (atlas.domain i : Set ChartPlane) ≠ 0)
    (hoverlap : ∀ i j, adj i j →
      (volume : Measure ChartPlane) (atlas.overlapSource i j : Set ChartPlane) ≠ 0)
    (boundary : W1p volume (atlas.domain root) p →L[ℝ] Y)
    (hboundary : letI := isFiniteMeasure_restrict_chart (hb root)
      boundary (W1p.const 1) ≠ 0) :
    ∃ C : ℝ≥0, ∀ u : atlas.Sections (p := p), u ∈ atlas.compatibleSubmodule hp_top →
      boundary (u root) = 0 →
      ‖u‖ ≤ (C : ℝ) * ‖fun i => W1p.gradient (u i)‖ := by
  classical
  let chartFinite (i : ι) : IsFiniteMeasure ((volume : Measure ChartPlane).restrict
      (atlas.domain i : Set ChartPlane)) := isFiniteMeasure_restrict_chart (hb i)
  let sourceFinite (i j : ι) : IsFiniteMeasure ((volume : Measure ChartPlane).restrict
      (atlas.overlapSource i j : Set ChartPlane)) :=
    isFiniteMeasure_restrict_chart ((hb i).subset (atlas.source_le i j))
  let targetFinite (i j : ι) : IsFiniteMeasure ((volume : Measure ChartPlane).restrict
      (atlas.overlapTarget i j : Set ChartPlane)) :=
    isFiniteMeasure_restrict_chart ((hb j).subset (atlas.target_le i j))
  let c (i : ι) : W1p volume (atlas.domain i) p := W1p.const 1
  let left (i j : ι) : W1p volume (atlas.domain i) p →L[ℝ]
      W1p volume (atlas.overlapSource i j) p := W1p.restrictL (atlas.source_le i j)
  let right (i j : ι) : W1p volume (atlas.domain j) p →L[ℝ]
      W1p volume (atlas.overlapSource i j) p :=
    ((atlas.transition i j).pullback hp_top).comp (W1p.restrictL (atlas.target_le i j))
  have hconst (i j : ι) : left i j (c i) = right i j (c j) := by
    change W1p.restrictL (atlas.source_le i j) (W1p.const 1) =
      (atlas.transition i j).pullback hp_top (W1p.restrictL (atlas.target_le i j) (W1p.const 1))
    rw [restrictL_const, restrictL_const, OrientedChartOverlap.pullback_const]
  have hnonzero (i j : ι) (hij : adj i j) : left i j (c i) ≠ 0 := by
    change W1p.restrictL (atlas.source_le i j) (W1p.const 1) ≠ 0
    rw [restrictL_const]
    exact W1p_const_one_ne_zero (hoverlap i j hij)
  choose K hK using fun i => exists_W1p_local_remainder (U := atlas.domain i)
    hp_top (hconv i) (hb i) (hvol i)
  obtain ⟨scalarTrace, hscalar, hscalar_zero⟩ := exists_normalized_trace boundary (c root) hboundary
  obtain ⟨C, hC⟩ := exists_poincare_bound_of_overlaps adj root connected left right c scalarTrace
    hscalar (fun i j _ => hconst i j) hnonzero K
  refine ⟨C, fun u hu hz => ?_⟩
  let d := ‖fun i => W1p.gradient (u i)‖
  choose m hm using fun i => hK i (u i)
  refine hC u m d (norm_nonneg _) (hscalar_zero _ hz) (fun i j _ => ?_) (fun i => ?_)
  · exact (atlas.mem_compatibleSubmodule hp_top u).1 hu i j
  · exact (hm i).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (NNReal.coe_nonneg _))

set_option maxHeartbeats 1000000 in
/-- The partition-weighted energy has a unique minimizer on a compatible
affine fiber of a bounded convex chart family. -/
theorem existsUnique_partitionEnergy_minimizer {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (adj : ι → ι → Prop) (root : ι) (connected : ∀ i, Relation.ReflTransGen adj root i)
    (hconv : ∀ i, Convex ℝ (atlas.domain i : Set ChartPlane))
    (hb : ∀ i, Bornology.IsBounded (atlas.domain i : Set ChartPlane))
    (hvol : ∀ i, (volume : Measure ChartPlane) (atlas.domain i : Set ChartPlane) ≠ 0)
    (hoverlap : ∀ i j, adj i j →
      (volume : Measure ChartPlane) (atlas.overlapSource i j : Set ChartPlane) ≠ 0)
    (boundary : W1p volume (atlas.domain root) p →L[ℝ] Y)
    (hboundary : letI := isFiniteMeasure_restrict_chart (hb root)
      boundary (W1p.const 1) ≠ 0)
    (partition : atlas.WeightedPartition) (fields : atlas.GradientFields)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hpositive : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef)
    (hcoeff : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (partition.original i x, partition.metric i x) ∈ K)
    (hw : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ partition.weighted i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (partition.weighted i x) (partition.metric i x))
    (Z : Submodule ℝ (atlas.compatibleSubmodule hp_top))
    (hZ : IsClosed (Z : Set (atlas.compatibleSubmodule hp_top)))
    (hZboundary : ∀ z : Z, boundary (z.val.val root) = 0)
    (lift : atlas.compatibleSubmodule hp_top) :
    let energy (u : atlas.Sections (p := p)) := ∑ i, ∫ x in (atlas.domain i : Set ChartPlane),
      partition.weighted i x * chartEnergyDensity (partition.metric i) (u i) x
    ∃! z : Z, ∀ w : Z, energy (lift + z.val).val ≤ energy (lift + w.val).val := by
  intro energy
  have hG (i : ι) : ∀ᵐ x ∂atlas.chartMeasure i, (partition.metric i x).PosDef :=
    (hcoeff i).mono fun _ hx => (hpositive _ hx).2
  obtain ⟨C, hC⟩ := atlas.exists_poincare_of_bounded_convex hp_top adj root connected
    hconv hb hvol hoverlap boundary hboundary
  obtain ⟨L, hL⟩ := atlas.exists_partition_coercivity hp_top partition hK hpositive hcoeff
  let D : ℝ := ((L : ℝ) * (Fintype.card ι : ℝ) / p.toReal) ^ p.toReal⁻¹
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hP (z : Z) : ‖(z.val : atlas.Sections (p := p))‖ ≤
      ((C * D.toNNReal : ℝ≥0) : ℝ) * ‖atlas.transformedGradient fields (z.val : atlas.Sections (p := p))‖ := by
    have hgrad := atlas.raw_gradient_le_transformed hp_top partition fields hG hw hfields L hL z.val.val z.val.property
    calc
      _ ≤ (C : ℝ) * ‖fun i => W1p.gradient (z.val.val i)‖ :=
        hC _ z.val.property (hZboundary z)
      _ ≤ (C : ℝ) * (D * ‖atlas.transformedGradient fields z.val.val‖) :=
        mul_le_mul_of_nonneg_left hgrad (NNReal.coe_nonneg _)
      _ = _ := by rw [NNReal.coe_mul, Real.coe_toNNReal D hD, mul_assoc]
  obtain ⟨z, hz⟩ := atlas.exists_fieldEnergy_minimizer hp hp_top fields Z hZ lift hP
  have heq (u : atlas.Sections (p := p)) : energy u = atlas.fieldEnergy fields u := by
    rw [atlas.fieldEnergy_eq_metricEnergy (zero_lt_one.trans hp).ne' hp_top fields u
      partition.metric partition.weighted hG hw hfields]
    apply Finset.sum_congr rfl
    intro i _
    simp only [chartEnergyDensity, ← mul_div_assoc, integral_div, chartMeasure]
  refine ⟨z, fun w => by simpa only [heq] using hz w, ?_⟩
  intro w hw
  exact atlas.eq_of_fieldEnergy_minimizers hp hp_top fields Z lift hP
    (fun t => by simpa only [heq] using hw t) hz

end SobolevChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.exists_poincare_of_bounded_convex

#print axioms PLaplaceGenus.SobolevChartFamily.existsUnique_partitionEnergy_minimizer
