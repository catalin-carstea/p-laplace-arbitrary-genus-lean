import AtlasEnergy
import LpEnergyVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus

namespace SobolevChartFamily

variable {ι : Type*} [Fintype ι] (atlas : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Sum of the chart fluxes of a section against a test section. -/
noncomputable def metricFluxIntegral (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (u w : atlas.Sections (p := p)) : ℝ :=
  ∑ i, ∫ x, σ i x * fluxPair p.toReal (G i x)
    (WithLp.ofLp (W1p.gradient (u i) x)) (WithLp.ofLp (W1p.gradient (w i) x))
      ∂atlas.chartMeasure i

set_option maxHeartbeats 550000 in
omit [Fintype ι] in
private theorem flatFlux_ae_eq_weighted (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : atlas.Sections (p := p)) (i : ι) :
    (fun x => fluxPair p.toReal 1
      (WithLp.ofLp (atlas.transformedGradient fields u i x))
      (WithLp.ofLp (atlas.transformedGradient fields w i x))) =ᵐ[atlas.chartMeasure i]
    fun x => σ i x * fluxPair p.toReal (G i x)
      (WithLp.ofLp (W1p.gradient (u i) x)) (WithLp.ofLp (W1p.gradient (w i) x)) := by
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  filter_upwards [hG i, hσ i, hfields i,
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u i)),
    lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (w i))] with x hGx hσx hAx hu hw
  change fluxPair p.toReal 1
    (WithLp.ofLp (lpFieldMap (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u i)) x))
    (WithLp.ofLp (lpFieldMap (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (w i)) x)) = _
  rw [hu, hw, hAx]
  exact (weighted_fluxPair_eq_factor hpreal hσx hGx _ _).symm

set_option maxHeartbeats 550000 in
omit [Fintype ι] in
/-- Every local weighted flux density is integrable. -/
theorem integrable_metricFlux (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : atlas.Sections (p := p)) (i : ι) :
    Integrable (fun x => σ i x * fluxPair p.toReal (G i x)
      (WithLp.ofLp (W1p.gradient (u i) x)) (WithLp.ofLp (W1p.gradient (w i) x)))
      (atlas.chartMeasure i) :=
  (integrable_flatFlux hp hp_top (atlas.transformedGradient fields u i)
    (atlas.transformedGradient fields w i)).congr
    (atlas.flatFlux_ae_eq_weighted hp hp_top fields G σ hG hσ hfields u w i)

/-- The interior flux at a section, assembled from the bounded flat
flux on each transformed chart gradient. -/
noncomputable def fieldFluxL (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields) (u : atlas.Sections (p := p)) :
    atlas.Sections (p := p) →L[ℝ] ℝ :=
  let D := atlas.transformedGradient fields
  ∑ i, (flatFluxL hp hp_top (D u i)).comp ((ContinuousLinearMap.proj i).comp D)

set_option maxHeartbeats 900000 in
/-- The assembled functional agrees with the weighted metric flux integral. -/
theorem fieldFluxL_apply_eq_metricFluxIntegral (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : atlas.Sections (p := p)) :
    atlas.fieldFluxL hp hp_top fields u w = atlas.metricFluxIntegral G σ u w := by
  unfold fieldFluxL metricFluxIntegral
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, flatFluxL_apply]
  exact Finset.sum_congr rfl fun i _ =>
    integral_congr_ae (atlas.flatFlux_ae_eq_weighted hp hp_top fields G σ hG hσ hfields u w i)

section

attribute [local instance] sectionNormedAddCommGroup

set_option maxHeartbeats 1550000 in
/-- The flux bound in the product Sobolev norm, expressed in terms of
the transformed gradients of the background. -/
theorem norm_fieldFluxL_le (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields) (u : atlas.Sections (p := p)) :
    ‖atlas.fieldFluxL hp hp_top fields u‖ ≤
      (∑ i, ‖atlas.transformedGradient fields u i‖ ^ (p.toReal - 1)) *
        ‖atlas.transformedGradient (p := p) fields‖ := by
  let D := atlas.transformedGradient (p := p) fields
  let B : ℝ := ∑ i, ‖D u i‖ ^ (p.toReal - 1)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  change ‖atlas.fieldFluxL hp hp_top fields u‖ ≤ B * ‖D‖
  apply (atlas.fieldFluxL hp hp_top fields u).opNorm_le_bound (mul_nonneg hB (norm_nonneg D))
  intro w
  have hsum : atlas.fieldFluxL hp hp_top fields u w =
      ∑ i, flatFluxL hp hp_top (D u i) (D w i) := by
    unfold fieldFluxL
    simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  rw [hsum]
  calc
    _ ≤ ∑ i, ‖flatFluxL hp hp_top (D u i) (D w i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖D u i‖ ^ (p.toReal - 1) * (‖D‖ * ‖w‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let F := flatFluxL hp hp_top (D u i)
      have hgrad : ‖D w i‖ ≤ ‖D‖ * ‖w‖ :=
        (norm_le_pi_norm (D w) i).trans (D.le_opNorm w)
      exact (F.le_opNorm (D w i)).trans
        (mul_le_mul (norm_flatFluxL_le hp hp_top (D u i)) hgrad
          (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc]

end

set_option maxHeartbeats 900000 in
/-- The assembled weighted metric flux is the first variation of the energy. -/
theorem hasDerivAt_fieldEnergy (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (u w : atlas.Sections (p := p)) :
    HasDerivAt (fun t : ℝ => atlas.fieldEnergy fields (u + t • w))
      (atlas.metricFluxIntegral G σ u w) 0 := by
  let D := atlas.transformedGradient (p := p) fields
  have hgrad (t : ℝ) : atlas.fieldEnergy fields (u + t • w) =
      ∑ i, ‖D u i + t • D w i‖ ^ p.toReal / p.toReal := by
    rw [atlas.fieldEnergy_eq_gradient (zero_lt_one.trans hp).ne' hp_top]
    change (∑ i, ‖D (u + t • w) i‖ ^ p.toReal / p.toReal) = _
    rw [D.map_add, D.map_smul]
    rfl
  have hflux (i : ι) :
      (∫ x, fluxPair p.toReal 1 (WithLp.ofLp (D u i x)) (WithLp.ofLp (D w i x))
        ∂atlas.chartMeasure i) =
      ∫ x, σ i x * fluxPair p.toReal (G i x)
        (WithLp.ofLp (W1p.gradient (u i) x)) (WithLp.ofLp (W1p.gradient (w i) x))
          ∂atlas.chartMeasure i := by
    exact integral_congr_ae (atlas.flatFlux_ae_eq_weighted hp hp_top fields G σ hG hσ hfields u w i)
  have hder := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => hasDerivAt_Lp_energy hp hp_top (D u i) (D w i))
  rw [show (fun t : ℝ => atlas.fieldEnergy fields (u + t • w)) =
    (fun t : ℝ => ∑ i, ‖D u i + t • D w i‖ ^ p.toReal / p.toReal) from funext hgrad]
  simpa only [metricFluxIntegral, hflux] using hder

set_option maxHeartbeats 900000 in
/-- A minimizer on the affine Dirichlet class has zero pairing with
every test variation in that class. -/
theorem metricFluxIntegral_eq_zero_of_minimal (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (Z : Submodule ℝ (atlas.compatibleSubmodule hp_top))
    (lift : atlas.compatibleSubmodule hp_top) (z : Z)
    (hz : ∀ w : Z, atlas.fieldEnergy fields (lift + z.val).val ≤
      atlas.fieldEnergy fields (lift + w.val).val) (v : Z) :
    atlas.metricFluxIntegral G σ (lift + z.val).val v.val.val = 0 := by
  let u : atlas.Sections (p := p) := (lift + z.val).val
  let f := fun t : ℝ => atlas.fieldEnergy fields (u + t • v.val.val)
  have hmin : IsMinOn f Set.univ 0 := by
    intro t _
    have heq : u + t • v.val.val = (lift + (z + t • v).val).val := by
      simp only [u, Submodule.coe_add, Submodule.coe_smul, add_assoc]
    change atlas.fieldEnergy fields (u + (0 : ℝ) • v.val.val) ≤
      atlas.fieldEnergy fields (u + t • v.val.val)
    rw [zero_smul, add_zero, heq]
    exact hz (z + t • v)
  have hlocal : IsLocalMin f 0 := hmin.isLocalMin Filter.univ_mem
  have hder := atlas.hasDerivAt_fieldEnergy hp hp_top fields G σ hG hσ hfields u v.val.val
  exact hder.deriv.symm.trans hlocal.deriv_eq_zero

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1250000 in
/-- On the affine Dirichlet class, vanishing of the first variation
in every test direction characterizes minimizers. -/
theorem minimal_iff_metricFluxIntegral_eq_zero (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i, 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂atlas.chartMeasure i,
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (Z : Submodule ℝ (atlas.compatibleSubmodule hp_top))
    (lift : atlas.compatibleSubmodule hp_top) (z : Z) :
    (∀ w : Z, atlas.fieldEnergy fields (lift + z.val).val ≤
      atlas.fieldEnergy fields (lift + w.val).val) ↔
    ∀ v : Z, atlas.metricFluxIntegral G σ (lift + z.val).val v.val.val = 0 := by
  refine ⟨atlas.metricFluxIntegral_eq_zero_of_minimal hp hp_top fields G σ
    hG hσ hfields Z lift z, ?_⟩
  intro htest w
  let u : atlas.Sections (p := p) := (lift + z.val).val
  let v : Z := w + (-1 : ℝ) • z
  let D := atlas.transformedGradient (p := p) fields
  let f := fun t : ℝ => atlas.fieldEnergy fields (u + t • v.val.val)
  let a : ℝ →ᵃ[ℝ] (∀ i, atlas.ChartLp p i) :=
    AffineMap.const ℝ ℝ (D u) + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (D v.val.val)).toAffineMap
  let E (q : ∀ i, atlas.ChartLp p i) := ∑ i, ‖q i‖ ^ p.toReal / p.toReal
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  let (i : ι) : UniformConvexSpace (atlas.ChartLp p i) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  let : ∀ i, StrictConvexSpace ℝ (atlas.ChartLp p i) := fun i => inferInstance
  have hstrict : StrictConvexOn ℝ Set.univ E := strictConvexOn_sum_norm_rpow_div hpreal
  have hcomp : f = E ∘ a := by
    funext t
    calc
      _ = ∑ i, ‖D (u + t • v.val.val) i‖ ^ p.toReal / p.toReal :=
        atlas.fieldEnergy_eq_gradient (zero_lt_one.trans hp).ne' hp_top fields (u + t • v.val.val)
      _ = _ := by
        rw [D.map_add, D.map_smul]
        rfl
  have hconv : ConvexOn ℝ Set.univ f := by
    rw [hcomp]
    exact hstrict.convexOn.comp_affineMap a
  have hzero : atlas.metricFluxIntegral G σ u v.val.val = 0 := htest v
  have hder : HasDerivAt f 0 0 := by
    simpa only [hzero] using
      atlas.hasDerivAt_fieldEnergy hp hp_top fields G σ hG hσ hfields u v.val.val
  have hle := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hder
  have hf₀ : f 0 = atlas.fieldEnergy fields (lift + z.val).val := by simp [f, u]
  have hf₁ : f 1 = atlas.fieldEnergy fields (lift + w.val).val := by
    dsimp only [f, u, v]
    simp only [one_smul, Submodule.coe_add, Submodule.coe_smul, neg_one_smul]
    congr 1
    abel
  have hd : 0 ≤ f 1 - f 0 := by simpa [slope] using hle
  exact sub_nonneg.mp (by simpa only [hf₀, hf₁] using hd)

end SobolevChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.hasDerivAt_fieldEnergy
#print axioms PLaplaceGenus.SobolevChartFamily.metricFluxIntegral_eq_zero_of_minimal

#print axioms PLaplaceGenus.SobolevChartFamily.minimal_iff_metricFluxIntegral_eq_zero

#print axioms PLaplaceGenus.SobolevChartFamily.integrable_metricFlux

#print axioms PLaplaceGenus.SobolevChartFamily.norm_fieldFluxL_le
