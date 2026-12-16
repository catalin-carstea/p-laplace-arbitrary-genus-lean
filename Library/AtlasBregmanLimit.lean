import AtlasVariation
import BregmanFlatIntegral
import FiniteBregmanSupport

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Topology BigOperators

namespace PLaplaceGenus.SobolevChartFamily

attribute [local instance] sectionNormedAddCommGroup

variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

/-- The finite sum of pointwise scaled remainders is the Bregman quotient
of the assembled energy. -/
theorem finiteScaledBregman_eq_fieldEnergy (fields : a.GradientFields)
    (u w : a.Sections (p := p)) (t : ℝ) :
    let D := a.transformedGradient fields
    let E := a.fieldEnergy fields
    let J := a.fieldFluxL hp hpTop fields u
    finiteScaledBregman a.chartMeasure (D u) (D w) t =
      2 / t ^ 2 * (E (u + t • w) - E u - t * J w) := by
  intro D E J
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hE (z : a.Sections (p := p)) : E z = ∑ i, ‖D z i‖ ^ p.toReal / p.toReal :=
    a.fieldEnergy_eq_gradient hp₀ hpTop fields z
  have hJ : J w = ∑ i, flatFluxL hp hpTop (D u i) (D w i) := by
    simp only [J, D, fieldFluxL, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  rw [hE (u + t • w), hE u, hJ, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold finiteScaledBregman
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_scaledBregman_flat hp hpTop]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]

/-- For fixed atlas Sobolev sections, the scaled bulk remainder tends to the
sum of the Euclidean conductivity energies of the transformed gradients. -/
theorem tendsto_fieldEnergy_scaledBregman (h₂ : 2 < p) (fields : a.GradientFields)
    (u w : a.Sections (p := p)) :
    let D := a.transformedGradient fields
    let E := a.fieldEnergy fields
    let J := a.fieldFluxL hp hpTop fields u
    Tendsto (fun t : ℝ => 2 / t ^ 2 * (E (u + t • w) - E u - t * J w)) (𝓝[≠] 0)
      (𝓝 (∑ i, ∫ x, (WithLp.ofLp (D w i x)) ⬝ᵥ
        conductivity p.toReal 1 (WithLp.ofLp (D u i x)) *ᵥ (WithLp.ofLp (D w i x)) ∂a.chartMeasure i)) := by
  intro D E J
  exact (tendsto_finiteScaledBregman a.chartMeasure hp hpTop h₂ (D u) (D w)).congr
    (a.finiteScaledBregman_eq_fieldEnergy hp hpTop fields u w)

omit [Fintype ι] in
set_option maxHeartbeats 1800000 in
/-- The flat conductivity integrand and the weighted metric integrand agree
almost everywhere on every chart, including where its weight vanishes. -/
theorem fieldConductivityDensity_ae_eq_metric (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hp₂ : p.toReal ≠ 2) (fields : a.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ σ i x)
    (hF : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : a.Sections (p := p)) (i : ι) :
    let D := a.transformedGradient fields
    (fun x => (WithLp.ofLp (D w i x)) ⬝ᵥ conductivity p.toReal 1
      (WithLp.ofLp (D u i x)) *ᵥ (WithLp.ofLp (D w i x))) =ᵐ[a.chartMeasure i]
    (fun x => σ i x * ((WithLp.ofLp (W1p.gradient (w i) x)) ⬝ᵥ conductivity p.toReal
      (G i x) (WithLp.ofLp (W1p.gradient (u i) x)) *ᵥ (WithLp.ofLp (W1p.gradient (w i) x)))) := by
  intro D
  have hR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  filter_upwards [hG i, hσ i, hF i,
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u i)),
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (w i))] with x hxG hxσ hxF hxu hxw
  let L := lpFieldMap (p := p) (fields.field i) (fields.measurable_field i)
    (fields.upper i) (fields.bound i)
  change (WithLp.ofLp (L (W1p.gradient (w i)) x)) ⬝ᵥ
    conductivity p.toReal 1 (WithLp.ofLp (L (W1p.gradient (u i)) x)) *ᵥ
    (WithLp.ofLp (L (W1p.gradient (w i)) x)) = _
  dsimp only [L]
  rw [hxu, hxw, hxF]
  exact (weighted_conductivity_square_eq_factor_of_ne_two hR hp₂ hxσ hxG _ _).symm

set_option maxHeartbeats 1800000 in
/-- On fixed compatible test sections, the scaled remainder for the metric
chart energy tends to the conductivity energy in the original coordinates. -/
theorem tendsto_fieldEnergy_scaledBregman_metric (hp : 1 < p) (hpTop : p ≠ ⊤) (h₂ : 2 < p) (fields : a.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ σ i x)
    (hF : ∀ i, ∀ᵐ x ∂a.chartMeasure i, fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : a.Sections (p := p)) :
    let E := a.fieldEnergy fields
    let J w := a.metricFluxIntegral G σ u w
    Tendsto (fun t : ℝ => 2 / t ^ 2 * (E (u + t • w) - E u - t * J w)) (𝓝[≠] 0)
      (𝓝 (∑ i, ∫ x, σ i x * ((WithLp.ofLp (W1p.gradient (w i) x)) ⬝ᵥ
        conductivity p.toReal (G i x) (WithLp.ofLp (W1p.gradient (u i) x)) *ᵥ
          (WithLp.ofLp (W1p.gradient (w i) x))) ∂a.chartMeasure i)) := by
  intro E J
  have hR : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop h₂
  have h := a.tendsto_fieldEnergy_scaledBregman hp hpTop h₂ fields u w
  dsimp only at h ⊢
  rw [a.fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields G σ hG hσ hF] at h
  have hlim : (∑ i, ∫ x, (WithLp.ofLp (a.transformedGradient fields w i x)) ⬝ᵥ
        conductivity p.toReal 1 (WithLp.ofLp (a.transformedGradient fields u i x)) *ᵥ
        (WithLp.ofLp (a.transformedGradient fields w i x)) ∂a.chartMeasure i) =
      ∑ i, ∫ x, σ i x * ((WithLp.ofLp (W1p.gradient (w i) x)) ⬝ᵥ
        conductivity p.toReal (G i x) (WithLp.ofLp (W1p.gradient (u i) x)) *ᵥ
        (WithLp.ofLp (W1p.gradient (w i) x))) ∂a.chartMeasure i := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    exact a.fieldConductivityDensity_ae_eq_metric hp hpTop (ne_of_gt hR) fields G σ hG hσ hF u w i
  exact hlim ▸ h

end PLaplaceGenus.SobolevChartFamily

#print axioms PLaplaceGenus.SobolevChartFamily.tendsto_fieldEnergy_scaledBregman

#print axioms PLaplaceGenus.SobolevChartFamily.tendsto_fieldEnergy_scaledBregman_metric

#print axioms PLaplaceGenus.SobolevChartFamily.finiteScaledBregman_eq_fieldEnergy
#print axioms PLaplaceGenus.SobolevChartFamily.fieldConductivityDensity_ae_eq_metric
