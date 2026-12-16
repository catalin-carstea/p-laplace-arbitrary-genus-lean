import AtlasBregmanLimit
import PartitionCriticalPropagation
import SubquadraticFixedIntegral

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal

namespace PLaplaceGenus.SobolevChartFamily

variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 2000000 in
/-- On a compatible partition, critical-set vanishing of the transformed
gradients passes to the actual weak gradients in every chart. -/
theorem raw_gradient_zero_of_transformed_gradient_zero
    (part : a.WeightedPartition) (fields : a.GradientFields)
    (hpos : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 < part.original i x)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hfields : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (part.weighted i x) (part.metric i x))
    (u w : a.compatibleSubmodule (p := p) hpTop)
    (hzero : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      a.transformedGradient fields u.1 i x = 0 → a.transformedGradient fields w.1 i x = 0) :
    ∀ i, ∀ᵐ x ∂a.chartMeasure i, W1p.gradient (u.1 i) x = 0 → W1p.gradient (w.1 i) x = 0 := by
  apply a.gradient_zero_propagates hpTop part u w hpos
  intro i
  filter_upwards [hG i, hw i, hfields i, hzero i,
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u.1 i)),
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (w.1 i))] with x hGx hwx hfx hzx hux hwx' hzeroU hn
  change a.transformedGradient fields u.1 i x = _ at hux
  change a.transformedGradient fields w.1 i x = _ at hwx'
  have hzeroDU : a.transformedGradient fields u.1 i x = 0 := by rw [hux, hzeroU, map_zero]
  have hzeroDW := hzx hzeroDU
  rw [hwx', hfx] at hzeroDW
  exact (energyFactorCLM_injective (lt_of_le_of_ne hwx (Ne.symm hn)) hGx)
    (hzeroDW.trans (map_zero _).symm)

include hp in
set_option maxHeartbeats 3300000 in
/-- The singular conductivity mass of an admissible compatible variation
controls its unweighted quadratic gradient in every chart. -/
theorem memLp_two_gradient_of_subquadratic_conductivity
    (hp₂ : p.toReal < 2) (part : a.WeightedPartition)
    (fields quadraticFields : a.GradientFields)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hpositive : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef)
    (hcoeff : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.original i x, part.metric i x) ∈ K)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hfields : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (part.weighted i x) (part.metric i x))
    (hquad : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      quadraticFields.field i x = energyFactorCLM 2 (part.weighted i x) (part.metric i x))
    (u w : a.compatibleSubmodule (p := p) hpTop)
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      Real.sqrt (lengthSq (part.metric i x) (WithLp.ofLp (W1p.gradient (u.1 i) x))) ≤ R)
    (hzero : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      a.transformedGradient fields u.1 i x = 0 → a.transformedGradient fields w.1 i x = 0)
    (hfin : ∀ i,
      let D := a.transformedGradient fields
      Integrable (fun x => WithLp.ofLp (D w.1 i x) ⬝ᵥ conductivity p.toReal 1
        (WithLp.ofLp (D u.1 i x)) *ᵥ WithLp.ofLp (D w.1 i x)) (a.chartMeasure i)) :
    ∀ i, MemLp (W1p.gradient (w.1 i) : ChartPlane → ChartPlane) 2 (a.chartMeasure i) := by
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  let C := R ^ (p.toReal - 2) * min 1 (p.toReal - 1)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hR _) (lt_min zero_lt_one (sub_pos.mpr hpR))
  have hG (i : ι) := (hcoeff i).mono fun _ hx => (hpositive _ hx).2
  have hpos (i : ι) := (hcoeff i).mono fun _ hx => (hpositive _ hx).1
  have hrawZero := a.raw_gradient_zero_of_transformed_gradient_zero hpTop part fields
    hpos hG hw hfields u w hzero
  let Q (i : ι) (x : ChartPlane) := part.weighted i x *
    (WithLp.ofLp (W1p.gradient (w.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
      (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (w.1 i) x))
  have hQ (i : ι) : Integrable (Q i) (a.chartMeasure i) :=
    (hfin i).congr
      (a.fieldConductivityDensity_ae_eq_metric hp hpTop (ne_of_lt hp₂) fields
        part.metric part.weighted hG hw hfields u.1 w.1 i)
  let E (i : ι) (x : ChartPlane) := part.weighted i x *
    chartEnergyDensityAtExponent 2 (part.metric i) (w.1 i) x
  let D₂ := a.transformedGradient (p := p) quadraticFields
  have hEeq (i : ι) : E i =ᵐ[a.chartMeasure i] fun x => ‖D₂ w.1 i x‖ ^ (2 : ℕ) / 2 := by
    filter_upwards [hG i, hw i, hquad i,
      lpFieldMap_ae (quadraticFields.field i) (quadraticFields.measurable_field i)
        (quadraticFields.upper i) (quadraticFields.bound i) (W1p.gradient (w.1 i))] with
      x hGx hwx hfx hx
    change D₂ w.1 i x = _ at hx
    have hnorm := norm_energyFactor_rpow_of_nonneg (by norm_num : (0 : ℝ) < 2) hwx hGx
      (W1p.gradient (w.1 i) x)
    change ‖energyFactorCLM 2 (part.weighted i x) (part.metric i x)
      (W1p.gradient (w.1 i) x)‖ ^ (2 : ℝ) = _ at hnorm
    rw [Real.rpow_two] at hnorm
    rw [hx, hfx, hnorm]
    simp only [E, chartEnergyDensityAtExponent, mul_div_assoc]
  have hEmeas (i : ι) : AEStronglyMeasurable (E i) (a.chartMeasure i) := by
    have h : AEStronglyMeasurable (fun x => ‖D₂ w.1 i x‖ ^ (2 : ℕ)) (a.chartMeasure i) :=
      (Lp.aestronglyMeasurable (D₂ w.1 i)).norm.pow 2
    have h' : AEStronglyMeasurable (fun x => ‖D₂ w.1 i x‖ ^ (2 : ℕ) / 2) (a.chartMeasure i) := by
      have hconst : AEStronglyMeasurable (fun _ : ChartPlane => (2 : ℝ)⁻¹) (a.chartMeasure i) :=
        aestronglyMeasurable_const
      have hm := h.mul hconst
      change AEStronglyMeasurable (fun x => ‖D₂ w.1 i x‖ ^ (2 : ℕ) * (2 : ℝ)⁻¹)
        (a.chartMeasure i) at hm
      simpa only [div_eq_mul_inv] using hm
    exact h'.congr (hEeq i).symm
  have hE₀ (i : ι) : ∀ᵐ x ∂a.chartMeasure i, 0 ≤ E i x := by
    filter_upwards [hEeq i] with x hx
    rw [hx]
    positivity
  have hE (i : ι) : Integrable (E i) (a.chartMeasure i) := by
    apply ((hQ i).div_const (2 * C)).mono_nonneg (hEmeas i) (hE₀ i)
    filter_upwards [hG i, hw i, hbound i, hrawZero i] with x hGx hwx hBx hzx
    have hz : WithLp.ofLp (W1p.gradient (u.1 i) x) = 0 →
        WithLp.ofLp (W1p.gradient (w.1 i) x) = 0 := by
      intro h
      have hz' := hzx (WithLp.ofLp_injective 2 (by simpa using h))
      simp [hz']
    have hb := energyDensity_two_le_conductivity_of_bounded_background hpR hp₂ hGx _ _ hBx hz
    have hweighted := mul_le_mul_of_nonneg_left hb hwx
    apply (le_div_iff₀ (mul_pos zero_lt_two hC)).mpr
    change part.weighted i x *
      (energyDensity 2 (part.metric i x) (WithLp.ofLp (W1p.gradient (w.1 i) x)) / 2) *
      (2 * C) ≤ Q i x
    convert hweighted using 1
    ring
  obtain ⟨L, hL⟩ := a.exists_partition_coercivity_at_exponent (by norm_num : (0 : ℝ) < 2)
    part hK hpositive hcoeff
  intro i
  have horiginal := (a.chart_energy_le_sum_weighted_at_exponent hpTop 2 part w.1 w.2 hE hE₀ i).1
  apply (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (W1p.gradient (w.1 i)))).mpr
  apply (horiginal.const_mul (L : ℝ)).mono_nonneg
    ((Lp.aestronglyMeasurable (W1p.gradient (w.1 i))).norm.pow 2) (Eventually.of_forall fun x => sq_nonneg _)
  exact (hL i).mono fun x hx => by
    change ‖W1p.gradient (w.1 i) x‖ ^ (2 : ℕ) ≤ (L : ℝ) *
      (part.original i x * chartEnergyDensityAtExponent 2 (part.metric i) (w.1 i) x)
    simpa only [Real.rpow_two, chartEnergyDensityAtExponent] using hx (W1p.gradient (w.1 i) x)

#print axioms raw_gradient_zero_of_transformed_gradient_zero
#print axioms memLp_two_gradient_of_subquadratic_conductivity

end PLaplaceGenus.SobolevChartFamily
