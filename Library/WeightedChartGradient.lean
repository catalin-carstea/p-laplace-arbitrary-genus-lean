import AtlasEnergy
import LpExponentInclusion

open MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.SobolevChartFamily
attribute [local instance] sectionNormedAddCommGroup
variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Apply bounded chart fields to the weak gradients and regard the resulting
fields as a single element of the finite Hilbert product. -/
noncomputable def weightedChartGradient (hp : 2 ≤ p) (fields : a.GradientFields)
    (hfinite : ∀ i, IsFiniteMeasure (a.chartMeasure i)) :
    a.Sections (p := p) →L[ℝ] PiLp 2 (fun i => a.ChartLp 2 i) := by
  classical
  let F : a.Sections (p := p) →L[ℝ] (∀ i, a.ChartLp 2 i) :=
    ContinuousLinearMap.pi fun i => by
      letI := hfinite i
      exact (LpExponent.inclusion (E := ChartPlane) (μ := a.chartMeasure i) hp).comp
        ((ContinuousLinearMap.proj i).comp (a.transformedGradient fields))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun i => a.ChartLp 2 i)).symm.toContinuousLinearMap.comp F

omit [Fintype ι] in
lemma weightedChartGradient_ae (hp : 2 ≤ p) (fields : a.GradientFields)
    (hfinite : ∀ i, IsFiniteMeasure (a.chartMeasure i)) (u : a.Sections (p := p)) (i : ι) :
    (weightedChartGradient a hp fields hfinite u i : ChartPlane → ChartPlane) =ᵐ[a.chartMeasure i]
      fun x => fields.field i x (W1p.gradient (u i) x) := by
  classical
  let := hfinite i
  have h := LpExponent.inclusion_coe (E := ChartPlane) (μ := a.chartMeasure i) hp
    (a.transformedGradient fields u i)
  have h' := lpFieldMap_ae (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (u i))
  exact h.trans h'

lemma weightedChartGradient_norm_sq (hp : 2 ≤ p) (fields : a.GradientFields)
    (hfinite : ∀ i, IsFiniteMeasure (a.chartMeasure i)) (u : a.Sections (p := p)) :
    ‖weightedChartGradient a hp fields hfinite u‖ ^ 2 =
      ∑ i, ‖weightedChartGradient a hp fields hfinite u i‖ ^ 2 := by
  exact PiLp.norm_sq_eq_of_L2 _ _

/-- The Hilbert norm represents the integral of the pointwise quadratic
energy summed over the charts. -/
theorem weightedChartGradient_norm_sq_eq_integral (hp : 2 ≤ p) (fields : a.GradientFields)
    (hfinite : ∀ i, IsFiniteMeasure (a.chartMeasure i)) (u : a.Sections (p := p)) :
    ‖weightedChartGradient a hp fields hfinite u‖ ^ 2 =
      ∑ i, ∫ x, ‖fields.field i x (W1p.gradient (u i) x)‖ ^ 2 ∂a.chartMeasure i := by
  rw [weightedChartGradient_norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnorm := norm_Lp_rpow_eq_integral (weightedChartGradient a hp fields hfinite u i)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  refine hnorm.trans (integral_congr_ae ?_)
  filter_upwards [weightedChartGradient_ae a hp fields hfinite u i] with x hx
  rw [hx]

#print axioms weightedChartGradient_norm_sq
#print axioms weightedChartGradient
#print axioms weightedChartGradient_ae
end PLaplaceGenus.SobolevChartFamily

#print axioms PLaplaceGenus.SobolevChartFamily.weightedChartGradient_norm_sq_eq_integral
