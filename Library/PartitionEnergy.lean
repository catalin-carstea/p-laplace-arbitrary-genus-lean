import AtlasEnergy
import PartitionIntegral

open MeasureTheory Set TauCeti TopologicalSpace
open Matrix
open scoped ENNReal NNReal

namespace PLaplaceGenus

namespace SobolevChartFamily

variable {ι : Type*} [Fintype ι] (atlas : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Local coordinate data for a partition-weighted energy. The sum law
records that the overlapping pieces recover the original weight. -/
structure WeightedPartition where
  metric : ι → ChartPlane → Mat₂
  original : ι → ChartPlane → ℝ
  weighted : ι → ChartPlane → ℝ
  transported : ι → ι → ChartPlane → ℝ
  metric_overlap : ∀ i j,
    let φ := atlas.transition i j
    ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      metric j (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * metric i x * (φ.jacobianMatrix x)⁻¹
  weight_overlap : ∀ i j,
    ∀ᵐ x ∂volume.restrict (atlas.overlapSource i j : Set ChartPlane),
      weighted j ((atlas.transition i j).toFun x) = transported i j x
  sum_weight : ∀ i, ∀ᵐ x ∂volume.restrict (atlas.domain i : Set ChartPlane),
    ∑ j, (atlas.overlapSource i j : Set ChartPlane).indicator (transported i j) x = original i x

/-- The coordinate energy density of a chart representative. -/
noncomputable def chartEnergyDensityAtExponent {U : Opens ChartPlane} (r : ℝ) (G : ChartPlane → Mat₂)
    (u : W1p volume U p) (x : ChartPlane) : ℝ :=
  energyDensity r (G x) (WithLp.ofLp (W1p.gradient u x)) / r

/-- The coordinate energy density of a chart representative. -/
noncomputable def chartEnergyDensity {U : Opens ChartPlane} (G : ChartPlane → Mat₂)
    (u : W1p volume U p) (x : ChartPlane) : ℝ :=
  energyDensity p.toReal (G x) (WithLp.ofLp (W1p.gradient u x)) / p.toReal

private theorem chartEnergyDensityAtExponent_restrict_ae {U V : Opens ChartPlane} (hUV : U ≤ V)
    (r : ℝ) (G : ChartPlane → Mat₂) (u : W1p volume V p) :
    chartEnergyDensityAtExponent r G (W1p.restrictL hUV u) =ᵐ[(volume : Measure ChartPlane).restrict (U : Set ChartPlane)]
      chartEnergyDensityAtExponent r G u := by
  filter_upwards [W1p.gradient_restrictL_ae hUV u] with x hx
  simp only [chartEnergyDensityAtExponent, hx]

set_option maxHeartbeats 500000 in
/-- One chart's original energy is bounded by the sum of the whole
partition-weighted chart energies. Each overlap contribution is
transported to its target chart before estimating it. -/
theorem chart_energy_le_sum_weighted_at_exponent (hp_top : p ≠ ∞) (r : ℝ)
    (partition : atlas.WeightedPartition) (u : atlas.Sections (p := p))
    (hu : u ∈ atlas.compatibleSubmodule hp_top)
    (hint : ∀ j, IntegrableOn (fun x => partition.weighted j x *
      chartEnergyDensityAtExponent r (partition.metric j) (u j) x) (atlas.domain j : Set ChartPlane))
    (hnonneg : ∀ j, ∀ᵐ x ∂volume.restrict (atlas.domain j : Set ChartPlane),
      0 ≤ partition.weighted j x * chartEnergyDensityAtExponent r (partition.metric j) (u j) x)
    (i : ι) :
    IntegrableOn (fun x => partition.original i x *
      chartEnergyDensityAtExponent r (partition.metric i) (u i) x) (atlas.domain i : Set ChartPlane) ∧
    (∫ x in (atlas.domain i : Set ChartPlane),
      partition.original i x * chartEnergyDensityAtExponent r (partition.metric i) (u i) x) ≤
    ∑ j, ∫ x in (atlas.domain j : Set ChartPlane),
      partition.weighted j x * chartEnergyDensityAtExponent r (partition.metric j) (u j) x := by
  have overlap (j : ι) :
      IntegrableOn (fun x => partition.transported i j x *
        chartEnergyDensityAtExponent r (partition.metric i) (u i) x) (atlas.overlapSource i j : Set ChartPlane) ∧
      (∫ x in (atlas.overlapSource i j : Set ChartPlane), partition.transported i j x *
        chartEnergyDensityAtExponent r (partition.metric i) (u i) x) =
      ∫ x in (atlas.overlapTarget i j : Set ChartPlane), partition.weighted j x *
        chartEnergyDensityAtExponent r (partition.metric j) (u j) x := by
    let φ := atlas.transition i j
    let u' := W1p.restrictL (atlas.target_le i j) (u j)
    have hleft := (atlas.mem_compatibleSubmodule hp_top u).1 hu i j
    have hsource := chartEnergyDensityAtExponent_restrict_ae (atlas.source_le i j) r (partition.metric i) (u i)
    have htarget := chartEnergyDensityAtExponent_restrict_ae (atlas.target_le i j) r (partition.metric j) (u j)
    rw [hleft] at hsource
    have hsrcMul : (fun x => partition.transported i j x *
        chartEnergyDensityAtExponent r (partition.metric i) (φ.pullback hp_top u') x) =ᵐ[
          volume.restrict (atlas.overlapSource i j : Set ChartPlane)]
        (fun x => partition.transported i j x * chartEnergyDensityAtExponent r (partition.metric i) (u i) x) := by
      filter_upwards [hsource] with x hx
      rw [hx]
    have htgtMul : (fun x => partition.weighted j x * chartEnergyDensityAtExponent r (partition.metric j) u' x) =ᵐ[
        volume.restrict (atlas.overlapTarget i j : Set ChartPlane)]
        (fun x => partition.weighted j x * chartEnergyDensityAtExponent r (partition.metric j) (u j) x) := by
      filter_upwards [htarget] with x hx
      rw [hx]
    have hintTarget := ((hint j).mono_set (atlas.target_le i j)).congr htgtMul.symm
    have hintSource := (φ.energy_overlap_integrableOn_iff_at_exponent hp_top r u'
      (partition.metric i) (partition.metric j) (partition.transported i j) (partition.weighted j)
      (partition.metric_overlap i j) (partition.weight_overlap i j)).1 hintTarget
    refine ⟨hintSource.congr hsrcMul, ?_⟩
    calc
      _ = ∫ x in (atlas.overlapSource i j : Set ChartPlane), partition.transported i j x *
            chartEnergyDensityAtExponent r (partition.metric i) (φ.pullback hp_top u') x :=
        integral_congr_ae hsrcMul.symm
      _ = ∫ x in (atlas.overlapTarget i j : Set ChartPlane), partition.weighted j x *
            chartEnergyDensityAtExponent r (partition.metric j) u' x :=
        (φ.energy_overlap_at_exponent hp_top r u' (partition.metric i) (partition.metric j)
          (partition.transported i j) (partition.weighted j)
          (partition.metric_overlap i j) (partition.weight_overlap i j)).symm
      _ = _ := integral_congr_ae htgtMul
  obtain ⟨hintOriginal, hsum⟩ := integral_finite_partition volume (atlas.domain i : Set ChartPlane)
    (fun j => (atlas.overlapSource i j : Set ChartPlane)) (partition.transported i)
    (chartEnergyDensityAtExponent r (partition.metric i) (u i)) (partition.original i)
    (fun j => (atlas.overlapSource i j).isOpen.measurableSet) (atlas.source_le i)
    (partition.sum_weight i) (fun j => (overlap j).1)
  refine ⟨hintOriginal, ?_⟩
  rw [hsum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [(overlap j).2]
  exact setIntegral_mono_set (hint j) (hnonneg j) (ae_of_all _ fun _ hx => atlas.target_le i j hx)

theorem chart_energy_le_sum_weighted (hp_top : p ≠ ∞)
    (partition : atlas.WeightedPartition) (u : atlas.Sections (p := p))
    (hu : u ∈ atlas.compatibleSubmodule hp_top)
    (hint : ∀ j, IntegrableOn (fun x => partition.weighted j x *
      chartEnergyDensity (partition.metric j) (u j) x) (atlas.domain j : Set ChartPlane))
    (hnonneg : ∀ j, ∀ᵐ x ∂volume.restrict (atlas.domain j : Set ChartPlane),
      0 ≤ partition.weighted j x * chartEnergyDensity (partition.metric j) (u j) x)
    (i : ι) :
    IntegrableOn (fun x => partition.original i x *
      chartEnergyDensity (partition.metric i) (u i) x) (atlas.domain i : Set ChartPlane) ∧
    (∫ x in (atlas.domain i : Set ChartPlane),
      partition.original i x * chartEnergyDensity (partition.metric i) (u i) x) ≤
    ∑ j, ∫ x in (atlas.domain j : Set ChartPlane),
      partition.weighted j x * chartEnergyDensity (partition.metric j) (u j) x :=
  atlas.chart_energy_le_sum_weighted_at_exponent hp_top p.toReal partition u hu hint hnonneg i

/-- Compact positive coefficient data supply uniform coercivity for the
original chart energies. -/
theorem exists_partition_coercivity_at_exponent {r : ℝ} (hr : 0 < r) (partition : atlas.WeightedPartition)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hpositive : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef)
    (hcoeff : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (partition.original i x, partition.metric i x) ∈ K) :
    ∃ L : ℝ≥0, ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, ∀ v : ChartPlane,
      ‖v‖ ^ r ≤ (L : ℝ) * (partition.original i x *
        (energyDensity r (partition.metric i x) (WithLp.ofLp v) / r)) := by
  obtain ⟨_, lower, hlower⟩ := exists_energyFactor_bounds hr hK hpositive
  let c : ℝ := (lower : ℝ) ^ r * r
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hr.le
  refine ⟨c.toNNReal, fun i => ?_⟩
  filter_upwards [hcoeff i] with x hx v
  obtain ⟨hwx, hGx⟩ := hpositive _ hx
  let A := energyFactorCLM r (partition.original i x) (partition.metric i x)
  have hv : ‖v‖ ≤ (lower : ℝ) * ‖A v‖ := (hlower _ hx).2 v
  have hfactor : ‖A v‖ ^ r = partition.original i x *
      energyDensity r (partition.metric i x) (WithLp.ofLp v) :=
    norm_energyFactor_rpow_of_nonneg hr hwx.le hGx (WithLp.ofLp v)
  calc
    _ ≤ ((lower : ℝ) * ‖A v‖) ^ r := Real.rpow_le_rpow (norm_nonneg _) hv hr.le
    _ = _ := by
      rw [Real.mul_rpow (NNReal.coe_nonneg _) (norm_nonneg _), hfactor, Real.coe_toNNReal c hc]
      dsimp only [c]
      field_simp [hr.ne']

theorem exists_partition_coercivity (hp_top : p ≠ ∞) (partition : atlas.WeightedPartition)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hpositive : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef)
    (hcoeff : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (partition.original i x, partition.metric i x) ∈ K) :
    ∃ L : ℝ≥0, ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, ∀ v : ChartPlane,
      ‖v‖ ^ p.toReal ≤ (L : ℝ) * (partition.original i x *
        (energyDensity p.toReal (partition.metric i x) (WithLp.ofLp v) / p.toReal)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  exact atlas.exists_partition_coercivity_at_exponent (ENNReal.toReal_pos hp₀ hp_top)
    partition hK hpositive hcoeff

set_option maxHeartbeats 1250000 in
/-- Uniform coercivity of the original coefficients controls the raw
chart gradients by the gradient used in the partition-weighted energy. -/
theorem raw_gradient_le_transformed (hp_top : p ≠ ∞)
    (partition : atlas.WeightedPartition) (fields : atlas.GradientFields)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (partition.metric i x).PosDef)
    (hw : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ partition.weighted i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (partition.weighted i x) (partition.metric i x))
    (L : ℝ≥0)
    (hcoercive : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, ∀ v : ChartPlane,
      ‖v‖ ^ p.toReal ≤ (L : ℝ) * (partition.original i x *
        (energyDensity p.toReal (partition.metric i x) (WithLp.ofLp v) / p.toReal)))
    (u : atlas.Sections (p := p)) (hu : u ∈ atlas.compatibleSubmodule hp_top) :
    ‖(fun i => W1p.gradient (u i) : ∀ i, atlas.ChartLp p i)‖ ≤
      ((L : ℝ) * (Fintype.card ι : ℝ) / p.toReal) ^ p.toReal⁻¹ *
        ‖atlas.transformedGradient fields u‖ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  let weighted (i : ι) := fun x => partition.weighted i x *
    chartEnergyDensity (partition.metric i) (u i) x
  let transformed := atlas.transformedGradient fields u
  have heq (i : ι) : weighted i =ᵐ[atlas.chartMeasure i]
      fun x => ‖transformed i x‖ ^ p.toReal / p.toReal := by
    filter_upwards [hG i, hw i, hfields i,
      lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
        (fields.bound i) (W1p.gradient (u i))] with x hGx hwx hAx hx
    change _ = ‖lpFieldMap (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u i)) x‖ ^ p.toReal / p.toReal
    rw [hx, hAx]
    have hnorm : ‖energyFactorCLM p.toReal (partition.weighted i x) (partition.metric i x)
        (W1p.gradient (u i) x)‖ ^ p.toReal =
      partition.weighted i x * energyDensity p.toReal (partition.metric i x)
        (WithLp.ofLp (W1p.gradient (u i) x)) :=
      norm_energyFactor_rpow_of_nonneg hp hwx hGx (WithLp.ofLp (W1p.gradient (u i) x))
    rw [hnorm]
    simp only [weighted, chartEnergyDensity, mul_div_assoc]
  have hint (i : ι) : Integrable (weighted i) (atlas.chartMeasure i) :=
    (((Lp.memLp (transformed i)).integrable_norm_rpow hp₀ hp_top).div_const _).congr (heq i).symm
  have hnonneg (i : ι) : ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ weighted i x := by
    filter_upwards [heq i] with x hx
    rw [hx]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp.le
  have hsum (i : ι) : (∫ x, weighted i x ∂atlas.chartMeasure i) =
      ‖transformed i‖ ^ p.toReal / p.toReal := by
    rw [norm_Lp_rpow_eq_integral (transformed i) hp₀ hp_top, ← integral_div]
    exact integral_congr_ae (heq i)
  let K : ℝ := (L : ℝ) * (Fintype.card ι : ℝ) / p.toReal
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change ‖(fun i => W1p.gradient (u i) : ∀ i, atlas.ChartLp p i)‖ ≤ K ^ p.toReal⁻¹ * ‖transformed‖
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg hK _) (norm_nonneg _))).2
  intro i
  have hpower : ‖W1p.gradient (u i)‖ ^ p.toReal ≤ K * ‖transformed‖ ^ p.toReal := by
    obtain ⟨hintOriginal, htotal⟩ :=
      atlas.chart_energy_le_sum_weighted hp_top partition u hu hint hnonneg i
    rw [norm_Lp_rpow_eq_integral _ hp₀ hp_top]
    calc
      _ ≤ ∫ x, (L : ℝ) * (partition.original i x *
          chartEnergyDensity (partition.metric i) (u i) x) ∂atlas.chartMeasure i :=
        integral_mono_ae ((Lp.memLp (W1p.gradient (u i))).integrable_norm_rpow hp₀ hp_top)
          (hintOriginal.const_mul (L : ℝ)) (by
            filter_upwards [hcoercive i] with x hx
            exact hx (W1p.gradient (u i) x))
      _ ≤ (L : ℝ) * ∑ j, ∫ x, weighted j x ∂atlas.chartMeasure j := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left htotal (NNReal.coe_nonneg _)
      _ ≤ K * ‖transformed‖ ^ p.toReal := by
        simp only [hsum]
        calc
          _ ≤ (L : ℝ) * ∑ _ : ι, ‖transformed‖ ^ p.toReal / p.toReal := by
            apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
            apply Finset.sum_le_sum
            intro j _
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm _ j) hp.le) hp.le
          _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K, div_eq_mul_inv]
            ring
  apply (Real.rpow_le_rpow_iff (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hK _) (norm_nonneg _)) hp).1
  rw [Real.mul_rpow (Real.rpow_nonneg hK _) (norm_nonneg _), ← Real.rpow_mul hK,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  exact hpower

end SobolevChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.chart_energy_le_sum_weighted_at_exponent

#print axioms PLaplaceGenus.SobolevChartFamily.raw_gradient_le_transformed

#print axioms PLaplaceGenus.SobolevChartFamily.exists_partition_coercivity
