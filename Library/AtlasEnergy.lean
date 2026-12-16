import FiniteGradient
import SobolevChartFamily
import FieldMap
import MetricSupport.MetricFactor
import NormPowerConvexity
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal NNReal

namespace PLaplaceGenus

namespace SobolevChartFamily

variable {ι : Type*} (atlas : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

noncomputable abbrev chartMeasure (i : ι) : Measure ChartPlane :=
  (volume : Measure ChartPlane).restrict (atlas.domain i : Set ChartPlane)

noncomputable abbrev ChartLp (p : ℝ≥0∞) (i : ι) := Lp ChartPlane p (atlas.chartMeasure i)

/-- A measurable operator field for each chart. The matrix factor may
include a nonnegative partition weight, so no individual lower bound
is required here. -/
structure GradientFields where
  field : ι → ChartPlane → ChartPlane →L[ℝ] ChartPlane
  measurable_field : ∀ i, AEStronglyMeasurable (field i) (atlas.chartMeasure i)
  upper : ι → ℝ≥0
  bound : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i), ‖field i x‖ ≤ upper i

/-- Apply the fields to the chart gradients. -/
noncomputable def transformedGradient (fields : atlas.GradientFields) :
    (atlas.Sections (p := p)) →L[ℝ] (∀ i, atlas.ChartLp p i) :=
  ContinuousLinearMap.pi fun i =>
    (lpFieldMap (fields.field i) (fields.measurable_field i) (fields.upper i) (fields.bound i)).comp
      (W1p.gradientL.comp (ContinuousLinearMap.proj i))

/-- Sum the chart integrals of the transformed weak gradients. -/
noncomputable def fieldEnergy [Fintype ι] (fields : atlas.GradientFields)
    (u : atlas.Sections (p := p)) : ℝ :=
  ∑ i, (∫ x, ‖fields.field i x (W1p.gradient (u i) x)‖ ^ p.toReal ∂(atlas.chartMeasure i)) / p.toReal

theorem fieldEnergy_eq_gradient [Fintype ι] (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields) (u : atlas.Sections (p := p)) :
    atlas.fieldEnergy fields u = ∑ i, ‖atlas.transformedGradient fields u i‖ ^ p.toReal / p.toReal := by
  unfold fieldEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (norm_lpFieldMap_rpow (fields.field i) (fields.measurable_field i)
    (fields.upper i) (fields.bound i) (W1p.gradient (u i)) hp₀ hp_top).symm

/-- Factoring the local metric energy allows partition weights to vanish. -/
theorem fieldEnergy_eq_metricEnergy [Fintype ι] (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields) (u : atlas.Sections (p := p))
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i), (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i), 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i),
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x)) :
    atlas.fieldEnergy fields u = ∑ i, (∫ x,
      σ i x * energyDensity p.toReal (G i x) (WithLp.ofLp (W1p.gradient (u i) x))
        ∂(atlas.chartMeasure i)) / p.toReal := by
  unfold fieldEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [hG i, hσ i, hfields i] with x hGx hσx hAx
  rw [hAx]
  exact norm_energyFactor_rpow_of_nonneg (ENNReal.toReal_pos hp₀ hp_top) hσx hGx
    (WithLp.ofLp (W1p.gradient (u i) x))

@[instance_reducible]
noncomputable def sectionNormedAddCommGroup [Fintype ι] :
    NormedAddCommGroup (atlas.Sections (p := p)) :=
  @Pi.normedAddCommGroup ι _ inferInstance (fun i =>
    (w1pSubmodule (volume : Measure ChartPlane) (atlas.domain i) p).toSubmodule.normedAddCommGroup)

attribute [local instance] sectionNormedAddCommGroup

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000 in
/-- Attainment of the summed chart energy for a compatible lift and
a closed space of variations. The single Poincaré estimate is on the
assembled gradient. -/
theorem exists_fieldEnergy_minimizer [Fintype ι] (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (Z : Submodule ℝ (atlas.compatibleSubmodule hp_top))
    (hZ : IsClosed (Z : Set (atlas.compatibleSubmodule hp_top)))
    (lift : atlas.compatibleSubmodule hp_top) {C : ℝ≥0}
    (hP : ∀ z : Z, ‖(z.val : atlas.Sections (p := p))‖ ≤ (C : ℝ) *
      ‖atlas.transformedGradient fields (z.val : atlas.Sections (p := p))‖) :
    ∃ z : Z, ∀ w : Z,
      atlas.fieldEnergy fields (↑(lift + z.val) : atlas.Sections (p := p)) ≤
        atlas.fieldEnergy fields (↑(lift + w.val) : atlas.Sections (p := p)) := by
  let : CompleteSpace (atlas.compatibleSubmodule hp_top) :=
    atlas.completeSpace_compatibleSubmodule hp_top
  let : CompleteSpace Z := hZ.completeSpace_coe
  let G := atlas.transformedGradient (p := p) fields
  let D : Z →L[ℝ] (∀ i, atlas.ChartLp p i) := G.comp
    ((atlas.compatibleSubmodule hp_top).subtypeL.comp Z.subtypeL)
  let a := G (lift : atlas.Sections (p := p))
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  have hRef : ∀ i, Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (atlas.ChartLp p i)) :=
    fun i => MeasureTheory.Lp.surjective_inclusionInDoubleDual
      (𝕜 := ℝ) (E := ChartPlane) (μ := atlas.chartMeasure i) hp hp_top
  have result : ∃ z : Z, ∀ w : Z,
      (∑ i, ‖a i + D z i‖ ^ p.toReal / p.toReal) ≤ ∑ i, ‖a i + D w i‖ ^ p.toReal / p.toReal :=
    @exists_minimal_finite_gradient_energy ι Z inferInstance inferInstance inferInstance inferInstance
      (fun i => atlas.ChartLp p i) inferInstance inferInstance hRef D C hP a p.toReal hpreal
  obtain ⟨z, hz⟩ := result
  refine ⟨z, fun w => ?_⟩
  rw [atlas.fieldEnergy_eq_gradient (zero_lt_one.trans hp).ne' hp_top,
    atlas.fieldEnergy_eq_gradient (zero_lt_one.trans hp).ne' hp_top]
  change (∑ i, ‖G ((lift + z.val).val) i‖ ^ p.toReal / p.toReal) ≤
    ∑ i, ‖G ((lift + w.val).val) i‖ ^ p.toReal / p.toReal
  simp only [Submodule.coe_add, map_add, Pi.add_apply]
  exact hz w

set_option maxHeartbeats 1250000 in
/-- The assembled gradient determines the minimizer on the affine
variation class when it controls the norm of the variations. -/
theorem eq_of_fieldEnergy_minimizers [Fintype ι] (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (Z : Submodule ℝ (atlas.compatibleSubmodule hp_top))
    (lift : atlas.compatibleSubmodule hp_top) {C : ℝ≥0}
    (hP : ∀ z : Z, ‖(z.val : atlas.Sections (p := p))‖ ≤ (C : ℝ) *
      ‖atlas.transformedGradient fields (z.val : atlas.Sections (p := p))‖)
    {z w : Z}
    (hz : ∀ t : Z, atlas.fieldEnergy fields (lift + z.val).val ≤
      atlas.fieldEnergy fields (lift + t.val).val)
    (hw : ∀ t : Z, atlas.fieldEnergy fields (lift + w.val).val ≤
      atlas.fieldEnergy fields (lift + t.val).val) :
    z = w := by
  let G := atlas.transformedGradient (p := p) fields
  let D : Z →L[ℝ] (∀ i, atlas.ChartLp p i) := G.comp
    ((atlas.compatibleSubmodule hp_top).subtypeL.comp Z.subtypeL)
  let a := G (lift : atlas.Sections (p := p))
  have hinj : Function.Injective D := by
    intro v t hvt
    have hzero : D (v - t) = 0 := calc
      _ = D v - D t := D.map_sub v t
      _ = 0 := by rw [hvt, sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Subtype.ext
    apply norm_le_zero_iff.mp
    change ‖((v - t).val : atlas.Sections (p := p))‖ ≤ 0
    calc
      _ ≤ (C : ℝ) * ‖D (v - t)‖ := hP (v - t)
      _ = 0 := by rw [hzero, norm_zero, mul_zero]
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  let (i : ι) : UniformConvexSpace (atlas.ChartLp p i) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  let : ∀ i, StrictConvexSpace ℝ (atlas.ChartLp p i) := fun i => inferInstance
  let energy (v : ∀ i, atlas.ChartLp p i) := ∑ i, ‖v i‖ ^ p.toReal / p.toReal
  have heq (v : Z) : atlas.fieldEnergy fields (lift + v.val).val = energy (a + D v) := by
    calc
      _ = ∑ i, ‖G ((lift + v.val).val) i‖ ^ p.toReal / p.toReal :=
        atlas.fieldEnergy_eq_gradient (zero_lt_one.trans hp).ne' hp_top fields (lift + v.val).val
      _ = _ := by
        simp only [Submodule.coe_add, map_add]
        rfl
  have hstrict : StrictConvexOn ℝ Set.univ energy := strictConvexOn_sum_norm_rpow_div hpreal
  exact eq_of_minimal_affine_gradient D.toLinearMap hinj a hstrict
    (fun t => by simpa only [ContinuousLinearMap.coe_coe, heq] using hz t)
    (fun t => by simpa only [ContinuousLinearMap.coe_coe, heq] using hw t)

set_option maxHeartbeats 600000 in
/-- The finite-chart metric energy attains its minimum over the lift plus
the closed variations whenever the assembled gradient controls their norm. -/
theorem exists_metricEnergy_minimizer [Fintype ι] (hp : 1 < p) (hp_top : p ≠ ∞)
    (fields : atlas.GradientFields)
    (G : ι → ChartPlane → Mat₂) (σ : ι → ChartPlane → ℝ)
    (hG : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i), (G i x).PosDef)
    (hσ : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i), 0 ≤ σ i x)
    (hfields : ∀ i, ∀ᵐ x ∂(atlas.chartMeasure i),
      fields.field i x = energyFactorCLM p.toReal (σ i x) (G i x))
    (Z : Submodule ℝ (atlas.compatibleSubmodule hp_top))
    (hZ : IsClosed (Z : Set (atlas.compatibleSubmodule hp_top)))
    (lift : atlas.compatibleSubmodule hp_top) {C : ℝ≥0}
    (hP : ∀ z : Z, ‖(z.val : atlas.Sections (p := p))‖ ≤ (C : ℝ) *
      ‖atlas.transformedGradient fields (z.val : atlas.Sections (p := p))‖) :
    let energy (u : atlas.Sections (p := p)) := ∑ i, (∫ x,
      σ i x * energyDensity p.toReal (G i x) (WithLp.ofLp (W1p.gradient (u i) x))
        ∂(atlas.chartMeasure i)) / p.toReal
    ∃ z : Z, ∀ w : Z, energy (lift + z.val).val ≤ energy (lift + w.val).val := by
  intro energy
  obtain ⟨z, hz⟩ := atlas.exists_fieldEnergy_minimizer hp hp_top fields Z hZ lift hP
  have heq (u : atlas.Sections (p := p)) : atlas.fieldEnergy fields u = energy u :=
    atlas.fieldEnergy_eq_metricEnergy (zero_lt_one.trans hp).ne' hp_top fields u G σ hG hσ hfields
  exact ⟨z, fun w => by simpa only [heq] using hz w⟩

end SobolevChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.exists_fieldEnergy_minimizer

#print axioms PLaplaceGenus.SobolevChartFamily.fieldEnergy_eq_metricEnergy

#print axioms PLaplaceGenus.SobolevChartFamily.exists_metricEnergy_minimizer

#print axioms PLaplaceGenus.SobolevChartFamily.eq_of_fieldEnergy_minimizers
