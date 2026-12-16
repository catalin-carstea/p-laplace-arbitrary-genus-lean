import ChartStrongWeakDivergence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter Function Set MeasureTheory Metric TopologicalSpace
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem setIntegral_sign_test_le_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {D : E → ℝ} (hD : ContinuousOn D Ω)
    (htest : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ q in Ω, φ q * D q) = 0) :
    ∀ q ∈ Ω, D q ≤ 0 := by
  intro q hq
  by_contra! hqP
  have hsub : Ω ∩ {x | 0 < D x} ∈ 𝓝 q := by
    have hc := (hD q hq).continuousAt (hΩ.mem_nhds hq)
    exact Filter.inter_mem (hΩ.mem_nhds hq) (hc.eventually (Ioi_mem_nhds hqP))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hsub
  let φ : ContDiffBump q := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hs : tsupport (φ : E → ℝ) ⊆ Ω ∩ {x | 0 < D x} := by
    rw [φ.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hb
  have hφ0 : φ q = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by change 0 ≤ r / 3; positivity))
  let F := fun x => φ x * D x
  have hF : ContinuousOn F Ω := φ.continuous.continuousOn.mul hD
  have hK : IsCompact (tsupport (φ : E → ℝ)) := φ.hasCompactSupport.isCompact
  have hI : IntegrableOn F Ω := by
    have hI₀ : Integrable (fun x => (tsupport (φ : E → ℝ)).indicator F x) volume :=
      ((hF.mono (hs.trans inter_subset_left)).integrableOn_compact hK).integrable_indicator hK.measurableSet
    apply hI₀.integrableOn.congr
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ tsupport (φ : E → ℝ)
      · exact indicator_of_mem hx F
      · change (tsupport (φ : E → ℝ)).indicator F x = φ x * D x
        rw [indicator_of_notMem hx, show φ x = 0 from image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hn : 0 ≤ᵐ[(volume : Measure E).restrict Ω] F := Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · exact mul_nonneg φ.nonneg (show 0 ≤ D x from (show 0 < D x from (hs hx).2).le)
    · change 0 ≤ φ x * D x
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hFp : 0 < F q := by simpa only [F, hφ0, one_mul] using hqP
  have hFq : ContinuousAt F q := (hF q hq).continuousAt (hΩ.mem_nhds hq)
  have hS : Function.support F ∩ Ω ∈ 𝓝 q := by
    filter_upwards [hFq.eventually (Ioi_mem_nhds hFp), hΩ.mem_nhds hq] with x hx hxΩ
    exact ⟨(show 0 < F x from hx).ne', hxΩ⟩
  have hIpos : 0 < ∫ x in Ω, F x := (setIntegral_pos_iff_support_of_nonneg_ae hn hI).2
    (Measure.measure_pos_of_mem_nhds volume hS)
  exact hIpos.ne' (htest φ φ.contDiff φ.hasCompactSupport (hs.trans inter_subset_left))

/-- A differentiable weak chart flux with continuous coordinate
divergence has zero classical divergence throughout the open chart. -/
theorem coordinateDivergence_eq_zero_of_smooth_tests
    {Ω : Set E} (hΩ : IsOpen Ω) {J : E → E}
    (hJ : DifferentiableOn ℝ J Ω) (hD : ContinuousOn (coordinateDivergence J) Ω)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ q in Ω, fderiv ℝ φ q (J q)) = 0) :
    ∀ q ∈ Ω, coordinateDivergence J q = 0 := by
  let D := coordinateDivergence J
  have htest (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
      (∫ q in Ω, φ q * D q) = 0 := by
    have h := setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence hΩ hJ hD
      (fun _ _ => rfl) (hφ.of_le (by simp)) hφK hφΩ
    rw [hweak φ hφ hφK hφΩ] at h
    exact neg_eq_zero.mp h.symm
  have hle := setIntegral_sign_test_le_zero hΩ hD htest
  have hge := setIntegral_sign_test_le_zero hΩ (D := fun q => -D q) hD.neg (fun φ hφ hφK hφΩ => by
    simp_rw [mul_neg, integral_neg, htest φ hφ hφK hφΩ, neg_zero])
  intro q hq
  exact le_antisymm (hle q hq) (neg_nonpos.mp (hge q hq))

/-- A continuous forcing density read from the divergence-form weak
law agrees pointwise with the classical divergence. The sign in the
weak law is the usual negative sign of integration by parts. -/
theorem coordinateDivergence_eq_of_forcing_smooth_tests
    {Ω : Set E} (hΩ : IsOpen Ω) {J : E → E} {F : E → ℝ}
    (hJ : DifferentiableOn ℝ J Ω) (hD : ContinuousOn (coordinateDivergence J) Ω)
    (hF : ContinuousOn F Ω)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ q in Ω, fderiv ℝ φ q (J q)) = -(∫ q in Ω, φ q * F q)) :
    ∀ q ∈ Ω, coordinateDivergence J q = F q := by
  let D := fun q => coordinateDivergence J q - F q
  have hCD : ContinuousOn D Ω := hD.sub hF
  have htest (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφK : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
      (∫ q in Ω, φ q * D q) = 0 := by
    have hI (V : E → ℝ) (hV : ContinuousOn V Ω) : IntegrableOn (fun q => φ q * V q) Ω := by
      let G := fun q => φ q * V q
      have hK : IsCompact (tsupport φ) := hφK.isCompact
      have hI : Integrable (fun q => (tsupport φ).indicator G q) volume :=
        (((hφ.continuous.continuousOn.mul hV).mono hφΩ).integrableOn_compact hK).integrable_indicator hK.measurableSet
      apply hI.integrableOn.congr
      exact Eventually.of_forall fun q => by
        by_cases hq : q ∈ tsupport φ
        · exact indicator_of_mem hq G
        · change (tsupport φ).indicator G q = φ q * V q
          rw [indicator_of_notMem hq, image_eq_zero_of_notMem_tsupport hq, zero_mul]
    have h := setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence hΩ hJ hD
      (fun _ _ => rfl) (hφ.of_le (by simp)) hφK hφΩ
    rw [hweak φ hφ hφK hφΩ] at h
    simp only [D, mul_sub, integral_sub (hI _ hD) (hI _ hF), (neg_injective h).symm, sub_self]
  have hle := setIntegral_sign_test_le_zero hΩ hCD htest
  have hge := setIntegral_sign_test_le_zero hΩ (D := fun q => -D q) hCD.neg (fun φ hφ hφK hφΩ => by
    simp_rw [mul_neg, integral_neg, htest φ hφ hφK hφΩ, neg_zero])
  intro q hq
  exact sub_eq_zero.mp (le_antisymm (hle q hq) (neg_nonpos.mp (hge q hq)))

/-- Compactly supported smooth tests separate continuous forcing densities
on an open Euclidean chart. -/
theorem eqOn_of_smooth_test_integrals
    {Ω : Set E} (hΩ : IsOpen Ω) {F G : E → ℝ}
    (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, φ x * F x) = ∫ x in Ω, φ x * G x) : EqOn F G Ω := by
  have h0 : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, φ x * (F x - G x)) = 0 := by
    intro φ hφ hφK hφΩ
    have hi (V : E → ℝ) (hV : ContinuousOn V Ω) : IntegrableOn (fun x => φ x * V x) Ω := by
      let f (x : E) := φ x * V x
      have hK := hφK.isCompact
      have hI : Integrable ((tsupport φ).indicator f) volume :=
        (((hφ.continuous.continuousOn.mul hV).mono hφΩ).integrableOn_compact hK).integrable_indicator
          hK.measurableSet
      apply hI.integrableOn.congr
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ tsupport φ
        · exact indicator_of_mem hx f
        · change (tsupport φ).indicator f x = φ x * V x
          rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
    simp_rw [mul_sub]
    rw [integral_sub (hi F hF) (hi G hG), h φ hφ hφK hφΩ, sub_self]
  have hle := setIntegral_sign_test_le_zero hΩ (hF.sub hG) h0
  have hge := setIntegral_sign_test_le_zero hΩ (hF.sub hG).neg (fun φ hφ hφK hφΩ => by
    change (∫ x in Ω, φ x * (-(F x - G x))) = 0
    rw [show (fun x => φ x * (-(F x - G x))) = fun x => -(φ x * (F x - G x)) from
      funext fun x => mul_neg .., integral_neg, h0 φ hφ hφK hφΩ, neg_zero])
  exact fun x hx => sub_eq_zero.mp (le_antisymm (hle x hx) (neg_nonpos.mp (hge x hx)))

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateDivergence_eq_zero_of_smooth_tests

#print axioms PLaplaceGenus.coordinateDivergence_eq_of_forcing_smooth_tests
#print axioms PLaplaceGenus.eqOn_of_smooth_test_integrals
