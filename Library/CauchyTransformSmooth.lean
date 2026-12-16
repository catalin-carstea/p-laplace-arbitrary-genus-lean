import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import CauchyTransformModulus

open MeasureTheory Set Metric Function Filter ComplexConjugate
open scoped Topology

namespace PLaplaceGenus

/-- Kernel integrability for bounded compactly supported data. -/
theorem integrable_sub_inv_smul_of_bdd {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hc : HasCompactSupport f) (w : ℂ) :
    Integrable fun z : ℂ => (w - z)⁻¹ • f z := by
  obtain ⟨C, hC⟩ := hb
  have hK := (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact hc
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport f)]
  · refine (hK.norm.mul_const C).mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable
        (by fun_prop : Measurable fun z : ℂ => (w - z)⁻¹)).smul hf.restrict
    · refine ae_of_all _ fun z => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)
  · intro z hz
    refine subset_tsupport f ?_
    intro h
    exact hz (by simp [h])

/-- Smooth splitting of the data near a point of an open set of smoothness. -/
theorem exists_smooth_split {f : ℂ → ℂ} (hc : HasCompactSupport f) {V : Set ℂ} (hV : IsOpen V)
    {n : ℕ∞} (hs : ContDiffOn ℝ n f V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∃ A : ℂ → ℂ, ContDiff ℝ n A ∧ HasCompactSupport A ∧ (fun z => f z - A z) =ᶠ[𝓝 z₀] 0 ∧
      HasCompactSupport (fun z => f z - A z) := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hbc : closedBall z₀ (r / 2) ⊆ V :=
    (closedBall_subset_ball (by linarith)).trans hrV
  have hts : tsupport (b : ℂ → ℝ) ⊆ V := by
    rw [b.tsupport_eq]; exact hbc
  refine ⟨fun z => (b z : ℂ) * f z, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ V
    · exact (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul
        ((hs.contDiffAt (hV.mem_nhds hx)))
    · have hx' : x ∉ tsupport (b : ℂ → ℝ) := fun h => hx (hts h)
      have : (fun z => (b z : ℂ) * f z) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · refine hc.mono ?_
    intro z hz
    exact right_ne_zero_of_mul hz
  · have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ ball z₀ (r / 4) := ball_mem_nhds z₀ (show (0:ℝ) < r / 4 by linarith)
    filter_upwards [h1] with z hz
    have : b z = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [this]
  · refine hc.mono ?_
    intro z hz h
    apply hz
    simp [h]

/-- Smoothness and the `bar∂` identity at one point, from a smooth splitting. -/
theorem cauchyTransform_split {f A : ℂ → ℂ} (hf : Integrable f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (hc : HasCompactSupport f) {n : ℕ∞} (hA : ContDiff ℝ n A) (hAc : HasCompactSupport A) :
    TauCeti.cauchyTransform f =
      TauCeti.cauchyTransform A + TauCeti.cauchyTransform (fun z => f z - A z) := by
  have hA0 : Continuous A := hA.continuous
  have hAi : Integrable A := hA0.integrable_of_hasCompactSupport hAc
  funext w
  have i1 := integrable_sub_inv_smul_of_bdd hf.1 hb hc w
  have i2 := (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport
    hA0 hAc
  have i3 : Integrable fun z : ℂ => (w - z)⁻¹ • (f z - A z) := by
    have := i1.sub i2
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, smul_sub]
  simp only [TauCeti.cauchyTransform_apply, Pi.add_apply]
  rw [← smul_add, ← integral_add i2 i3]
  congr 2
  funext z
  simp only [smul_sub, add_sub_cancel]

/-- **Local smoothness of the Cauchy transform.** -/
theorem contDiffOn_cauchyTransform {f : ℂ → ℂ} (hf : Integrable f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (hc : HasCompactSupport f) {V : Set ℂ} (hV : IsOpen V) {n : ℕ∞}
    (hs : ContDiffOn ℝ n f V) : ContDiffOn ℝ n (TauCeti.cauchyTransform f) V := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨A, hA, hAc, hev, hBc⟩ := exists_smooth_split hc hV hs hz₀
  rw [cauchyTransform_split hf hb hc hA hAc]
  refine (hAc.contDiff_cauchyTransform hA).contDiffAt.add ?_
  set B : ℂ → ℂ := fun z => f z - A z with hBdef
  have hBi : Integrable B := hf.sub (hA.continuous.integrable_of_hasCompactSupport hAc)
  have hz : z₀ ∉ tsupport B := by
    rw [notMem_tsupport_iff_eventuallyEq]; exact hev
  have hd := TauCeti.differentiableOn_cauchyTransform_compl_tsupport hBi
  have hopen : IsOpen (tsupport B)ᶜ := (isClosed_tsupport B).isOpen_compl
  exact ((hd.contDiffOn hopen (n := n)).restrict_scalars ℝ).contDiffAt (hopen.mem_nhds hz)

/-- **Classical `bar∂` identity.** -/
theorem conjWirtingerDeriv_cauchyTransform_apply_one {f : ℂ → ℂ} (hf : Integrable f)
    (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hc : HasCompactSupport f) {V : Set ℂ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ 1 f V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform f) z₀ 1 = f z₀ := by
  obtain ⟨A, hA, hAc, hev, hBc⟩ := exists_smooth_split hc hV hs hz₀
  have hsplit := cauchyTransform_split hf hb hc hA hAc
  set B : ℂ → ℂ := fun z => f z - A z with hBdef
  have hBi : Integrable B := hf.sub (hA.continuous.integrable_of_hasCompactSupport hAc)
  have hz : z₀ ∉ tsupport B := by
    rw [notMem_tsupport_iff_eventuallyEq]; exact hev
  have hBd : DifferentiableAt ℂ (TauCeti.cauchyTransform B) z₀ :=
    (TauCeti.hasDerivAt_cauchyTransform_of_notMem_tsupport hBi hz).differentiableAt
  have hAd : DifferentiableAt ℝ (TauCeti.cauchyTransform A) z₀ :=
    ((hAc.contDiff_cauchyTransform (n := 1) hA) |>.differentiable (by simp)) z₀
  have hBd' : DifferentiableAt ℝ (TauCeti.cauchyTransform B) z₀ := hBd.restrictScalars ℝ
  rw [hsplit]
  have := TauCeti.conjWirtingerDeriv_add hAd hBd'
  have h2 : TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform A + TauCeti.cauchyTransform B) z₀ =
      TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform A) z₀ +
        TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform B) z₀ := this
  rw [h2, hBd.conjWirtingerDeriv_eq_zero]
  simp only [add_zero]
  rw [hAc.conjWirtingerDeriv_cauchyTransform hA z₀]
  have := hev.self_of_nhds
  simp only [Pi.zero_apply, hBdef] at this
  exact (sub_eq_zero.mp this).symm

#print axioms contDiffOn_cauchyTransform
#print axioms conjWirtingerDeriv_cauchyTransform_apply_one

end PLaplaceGenus
