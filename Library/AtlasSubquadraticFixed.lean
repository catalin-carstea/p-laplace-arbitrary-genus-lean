import AtlasBregmanLimit
import SubquadraticFixedIntegral

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Topology BigOperators

namespace PLaplaceGenus.SobolevChartFamily

variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

include hp hpTop in
omit [Fintype ι] in
set_option maxHeartbeats 1500000 in
/-- A variation whose gradient vanishes on the actual critical set also
vanishes on the zero set of the fields transformed by a partition. -/
theorem transformed_gradient_zero_of_raw_gradient_zero
    (fields : a.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (G i x).PosDef)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ σ i x)
    (hF : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : a.Sections (p := p))
    (hzero : ∀ i, ∀ᵐ x ∂a.chartMeasure i, W1p.gradient (u i) x = 0 → W1p.gradient (w i) x = 0) :
    ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      a.transformedGradient fields u i x = 0 → a.transformedGradient fields w i x = 0 := by
  intro i
  filter_upwards [hG i, hw i, hF i, hzero i,
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u i)),
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (w i))] with x hGx hwx hfx hzx hux hwx' hz
  change a.transformedGradient fields u i x = _ at hux
  change a.transformedGradient fields w i x = _ at hwx'
  rw [hux, hfx] at hz
  rw [hwx', hfx]
  rcases hwx.eq_or_lt with h | h
  · have hpow := norm_energyFactor_rpow_of_nonneg
      (ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop) hwx hGx (W1p.gradient (w i) x)
    rw [← h, zero_mul, Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg _)] at hpow
    rw [← h]
    exact norm_eq_zero.mp hpow.1
  · have hinj := energyFactorCLM_injective (p := p.toReal) h hGx
    have hu : W1p.gradient (u i) x = 0 := hinj (hz.trans (map_zero _).symm)
    rw [hzx hu, map_zero]

include hp hpTop in
set_option maxHeartbeats 2300000 in
/-- The fixed-competitor remainder tends to the finite subquadratic
conductivity energy on the singular admissible class. -/
theorem tendsto_finiteScaledBregman_subquadratic_metric
    (hp₂ : p < 2) (fields : a.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (G i x).PosDef)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ σ i x)
    (hF : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : a.Sections (p := p))
    (hzero : ∀ i, ∀ᵐ x ∂a.chartMeasure i, W1p.gradient (u i) x = 0 → W1p.gradient (w i) x = 0)
    (hfin : ∀ i, Integrable (fun x => σ i x * (WithLp.ofLp (W1p.gradient (w i) x) ⬝ᵥ
      conductivity p.toReal (G i x) (WithLp.ofLp (W1p.gradient (u i) x)) *ᵥ
        WithLp.ofLp (W1p.gradient (w i) x))) (a.chartMeasure i)) :
    let D := a.transformedGradient fields
    Tendsto (finiteScaledBregman a.chartMeasure (D u) (D w)) (𝓝[≠] 0)
      (𝓝 (∑ i, ∫ x, σ i x * (WithLp.ofLp (W1p.gradient (w i) x) ⬝ᵥ
      conductivity p.toReal (G i x) (WithLp.ofLp (W1p.gradient (u i) x)) *ᵥ
        WithLp.ofLp (W1p.gradient (w i) x)) ∂a.chartMeasure i)) := by
  intro D
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  have hcrit := a.transformed_gradient_zero_of_raw_gradient_zero hp hpTop fields G σ hG hw hF u w hzero
  unfold finiteScaledBregman
  apply tendsto_finsetSum Finset.univ
  intro i _
  have heq := a.fieldConductivityDensity_ae_eq_metric hp hpTop (ne_of_lt hp₂R)
    fields G σ hG hw hF u w i
  rw [← integral_congr_ae heq]
  exact tendsto_integral_scaledBregman_subquadratic hp hp₂ (D u i) (D w i)
    (hcrit i) ((hfin i).congr heq.symm)

#print axioms transformed_gradient_zero_of_raw_gradient_zero
#print axioms tendsto_finiteScaledBregman_subquadratic_metric

end PLaplaceGenus.SobolevChartFamily
