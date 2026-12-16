import AtlasVariation
import LpFluxContinuity

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators

namespace PLaplaceGenus.SobolevChartFamily

attribute [local instance] sectionNormedAddCommGroup

variable {ι : Type*} [Fintype ι] (atlas : SobolevChartFamily ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

set_option maxHeartbeats 1000000 in
/-- The assembled interior flux is continuous in the background section in operator norm. -/
theorem continuous_fieldFluxL (hp : 1 < p) (hpTop : p ≠ ⊤)
    (fields : atlas.GradientFields) (hfinite : ∀ i, IsFiniteMeasure (atlas.chartMeasure i)) :
    Continuous (atlas.fieldFluxL hp hpTop fields) := by
  classical
  let D := atlas.transformedGradient (p := p) fields
  let grad (i : ι) := (ContinuousLinearMap.proj i).comp D
  change Continuous (fun u : atlas.Sections (p := p) =>
    ∑ i, (flatFluxL hp hpTop (D u i)).comp (grad i))
  refine continuous_finsetSum _ fun i _ => ?_
  let := hfinite i
  have hflat : Continuous (fun u : atlas.Sections (p := p) => flatFluxL hp hpTop (D u i)) :=
    (continuous_flatFluxL hp hpTop).comp (grad i).continuous
  exact hflat.clm_comp_const (grad i)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The assembled interior flux is a supporting functional for the chart energy. -/
theorem fieldFluxL_apply_le_fieldEnergy_sub (hp : 1 < p) (hpTop : p ≠ ⊤)
    (fields : atlas.GradientFields) (G : ι → ChartPlane → Mat₂)
    (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hw : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hF : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u v : atlas.Sections (p := p)) :
    atlas.fieldFluxL hp hpTop fields u (v - u) ≤ atlas.fieldEnergy fields v - atlas.fieldEnergy fields u := by
  let D := atlas.transformedGradient (p := p) fields
  let a : ℝ →ᵃ[ℝ] (∀ i, atlas.ChartLp p i) := AffineMap.const ℝ ℝ (D u) +
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (D (v - u))).toAffineMap
  let E (q : ∀ i, atlas.ChartLp p i) := ∑ i, ‖q i‖ ^ p.toReal / p.toReal
  let f (t : ℝ) := atlas.fieldEnergy fields (u + t • (v - u))
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  let (i : ι) : UniformConvexSpace (atlas.ChartLp p i) :=
    MeasureTheory.Lp.uniformConvexSpace hp hpTop
  let : ∀ i, StrictConvexSpace ℝ (atlas.ChartLp p i) := fun _ => inferInstance
  have hcomp : f = E ∘ a := by
    funext t
    rw [show f t = atlas.fieldEnergy fields (u + t • (v - u)) from rfl]
    rw [atlas.fieldEnergy_eq_gradient (zero_lt_one.trans hp).ne' hpTop]
    change (∑ i, ‖D (u + t • (v - u)) i‖ ^ p.toReal / p.toReal) = _
    rw [map_add, map_smul]
    rfl
  have hconv : ConvexOn ℝ univ f := by
    rw [hcomp]
    exact (strictConvexOn_sum_norm_rpow_div hpR).convexOn.comp_affineMap a
  have hd : HasDerivAt f (atlas.fieldFluxL hp hpTop fields u (v - u)) 0 := by
    rw [atlas.fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields G σ hG hw hF]
    exact atlas.hasDerivAt_fieldEnergy hp hpTop fields G σ hG hw hF u (v - u)
  have hle := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simpa [slope, f, add_sub_cancel_left] using hle

end PLaplaceGenus.SobolevChartFamily

#print axioms PLaplaceGenus.SobolevChartFamily.continuous_fieldFluxL
#print axioms PLaplaceGenus.SobolevChartFamily.fieldFluxL_apply_le_fieldEnergy_sub
