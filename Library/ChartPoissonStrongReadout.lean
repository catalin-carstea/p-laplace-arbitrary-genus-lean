import ChartStrongWeakDivergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem integrable_compact_test_mul {Ω : Set E} (hΩ : IsOpen Ω)
    {g φ : E → ℝ} (hg : ContinuousOn g Ω) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    Integrable (fun x => φ x * g x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hφ.continuousAt.mul ((hg x hx).continuousAt (hΩ.mem_nhds hx))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφs h))
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hzero] with y hy
      rw [show φ y = 0 from hy, zero_mul]
  · exact hφc.mul_right

/-- A continuous classical flux divergence agrees pointwise with its
continuous tested forcing on the open chart. -/
theorem eqOn_of_chartPoisson_weak_tests {Ω : Set E} (hΩ : IsOpen Ω)
    {J : E → E} (hJ : DifferentiableOn ℝ J Ω)
    {d g : E → ℝ} (hd : ContinuousOn d Ω) (hg : ContinuousOn g Ω)
    (hdiv : ∀ x ∈ Ω, coordinateDivergence J x = d x)
    (htest : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, fderiv ℝ φ x (J x)) = -(∫ x in Ω, g x * φ x)) :
    EqOn d g Ω := by
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := (volume : Measure E)) ((hd.sub hg).locallyIntegrableOn hΩ.measurableSet) ?_
  · apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E)) _ hΩ hd hg
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mpr hae] with x hx
    exact sub_eq_zero.mp hx
  intro φ hφ hφc hφs
  have heq := setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence hΩ hJ hd hdiv
    (hφ.of_le (by simp)) hφc hφs
  have htd := integrable_compact_test_mul hΩ hd hφ.continuous hφc hφs
  have htg := integrable_compact_test_mul hΩ hg hφ.continuous hφc hφs
  have hEq : (∫ x in Ω, φ x * d x) = ∫ x in Ω, φ x * g x := by
    apply neg_injective
    rw [← heq, htest φ hφ hφs]
    simp only [mul_comm]
  have hout : ∀ᵐ x : E, x ∉ Ω → φ x • (d x - g x) = 0 :=
    Eventually.of_forall fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))]
  change (∫ x : E, φ x • (d x - g x)) = 0
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hout]
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub htd.integrableOn htg.integrableOn, hEq, sub_self]

end PLaplaceGenus

#print axioms PLaplaceGenus.eqOn_of_chartPoisson_weak_tests
