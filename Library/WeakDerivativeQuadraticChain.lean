module

public import WeakDerivativeBoundedChain
import WeakDerivativeGrowthTruncations
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

public section

noncomputable section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

namespace PLaplaceGenus

theorem tendsto_lintegral_eNorm_sub_of_eventually_eq
    {E V : Type*} [MeasurableSpace E] {ν : Measure E} [NormedAddCommGroup V]
    {B : E → ℝ} (hB : Integrable B ν) (hBs : ∀ x, 0 ≤ B x)
    (a : ℕ → E → V) (b : E → V) (K : ℝ) (hK : 0 ≤ K)
    (haC : ∀ n, AEStronglyMeasurable (a n) ν) (hbC : AEStronglyMeasurable b ν)
    (hKb : ∀ n x, ‖a n x - b x‖ ≤ K * B x)
    (he : ∀ x, ∀ᶠ n : ℕ in atTop, a n x = b x) :
    Tendsto (fun n => ∫⁻ x, ‖a n x - b x‖ₑ ∂ν) atTop (𝓝 0) := by
  have hf : (∫⁻ x, ENNReal.ofReal (K * B x) ∂ν) ≠ (∞ : ℝ≥0∞) := by
    have hfin := (hB.const_mul K).hasFiniteIntegral.ne
    simpa only [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hK (hBs _))] using hfin
  have H := tendsto_lintegral_of_dominated_convergence' (μ := ν)
    (f := fun _ => 0) (fun x => ENNReal.ofReal (K * B x))
    (fun n => ((haC n).sub hbC).eNorm)
    (fun n => Eventually.of_forall fun x => by
      change ‖a n x - b x‖ₑ ≤ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hKb n x)) hf
    (Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ((he x).mono fun n hn => ?_)
      change 0 = ‖a n x - b x‖ₑ
      rw [hn, sub_self, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero])
  simpa only [lintegral_zero, Pi.sub_apply] using H

set_option maxHeartbeats 6500000 in
/-- Weak composition on a finite-measure open set when the outer map
has at most quadratic growth and its derivative has at most linear
growth. The input and its weak derivative need only belong to L². -/
theorem hasWeakFDerivOn_contDiff_comp_of_quadratic_growth
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {Ω : Opens E} [IsFiniteMeasure (μ.restrict (Ω : Set E))]
    {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn μ Ω u Du) (hu₂ : MemLp u 2 (μ.restrict (Ω : Set E)))
    (hDu₂ : MemLp Du 2 (μ.restrict (Ω : Set E)))
    {g : F → G} (hg : ContDiff ℝ 1 g) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ x, ‖g x‖ ≤ M * (1 + ‖x‖^2))
    (hD : ∀ x, ‖fderiv ℝ g x‖ ≤ M * (1 + ‖x‖)) :
    HasWeakFDerivOn μ Ω (g ∘ u) (fun x => (fderiv ℝ g (u x)).comp (Du x)) := by
  let ν := μ.restrict (Ω : Set E)
  let B := fun x => 1 + ‖u x‖^2 + ‖Du x‖^2
  have hBs (x : E) : 0 ≤ B x := by dsimp only [B]; positivity
  have hB : Integrable B ν :=
    ((integrable_const (1 : ℝ)).add ((memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).1 hu₂)).add
      ((memLp_two_iff_integrable_sq_norm hDu₂.aestronglyMeasurable).1 hDu₂)
  obtain ⟨gn, C, hC, hgn, hGbd, hGn, hDn, hLim⟩ :=
    exists_c1_bounded_derivative_approximations_of_quadratic_growth hg hM hG hD
  let J := fun x => (fderiv ℝ g (u x)).comp (Du x)
  let Jn := fun n x => (fderiv ℝ (gn n) (u x)).comp (Du x)
  have hJbd (k : ℝ) (hk : 0 ≤ k) (F : F → F →L[ℝ] G)
      (hF : ∀ z, ‖F z‖ ≤ k * (1 + ‖z‖)) (x : E) :
      ‖(F (u x)).comp (Du x)‖ ≤ k * B x := by
    have h₁ := (F (u x)).opNorm_comp_le (Du x)
    have h₂ := mul_le_mul_of_nonneg_right (hF (u x)) (norm_nonneg (Du x))
    have h₃ : (1 + ‖u x‖) * ‖Du x‖ ≤ B x := by
      dsimp only [B]
      nlinarith [sq_nonneg (‖Du x‖ - 1), sq_nonneg (‖u x‖ - ‖Du x‖)]
    exact h₁.trans (h₂.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ hk))
  have hgb (x : E) : ‖g (u x)‖ ≤ M * B x :=
    (hG _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM)
  have hgnb (n : ℕ) (x : E) : ‖gn n (u x)‖ ≤ M * B x :=
    (hGn n _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM)
  have hGC : AEStronglyMeasurable (g ∘ u) ν := hg.continuous.comp_aestronglyMeasurable hu₂.aestronglyMeasurable
  have hGnC (n : ℕ) : AEStronglyMeasurable (gn n ∘ u) ν :=
    (hgn n).continuous.comp_aestronglyMeasurable hu₂.aestronglyMeasurable
  have hJC : AEStronglyMeasurable J ν :=
    (ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_aestronglyMeasurable₂
      ((hg.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      hDu₂.aestronglyMeasurable
  have hJnC (n : ℕ) : AEStronglyMeasurable (Jn n) ν :=
    (ContinuousLinearMap.compL ℝ E F G).continuous₂.comp_aestronglyMeasurable₂
      (((hgn n).continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      hDu₂.aestronglyMeasurable
  have hGi : Integrable (g ∘ u) ν := (hB.const_mul M).mono' hGC (Eventually.of_forall hgb)
  have hJi : Integrable J ν := (hB.const_mul M).mono' hJC
    (Eventually.of_forall (hJbd M hM (fderiv ℝ g) hD))
  have hn (n : ℕ) : HasWeakFDerivOn μ Ω (gn n ∘ u) (Jn n) := by
    obtain ⟨Mn, hMn⟩ := hGbd n
    exact hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv hu (hgn n) hMn
  have htG : Tendsto (fun n => ∫⁻ x, ‖gn n (u x) - g (u x)‖ₑ ∂ν) atTop (𝓝 0) :=
    tendsto_lintegral_eNorm_sub_of_eventually_eq hB hBs (fun n => gn n ∘ u) (g ∘ u) (M + M) (add_nonneg hM hM) hGnC hGC
      (fun n x => (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add (hgnb n x) (hgb x)))
      (fun x => (hLim (u x)).mono fun _ hx => hx.1)
  have htJ : Tendsto (fun n => ∫⁻ x, ‖Jn n x - J x‖ₑ ∂ν) atTop (𝓝 0) :=
    tendsto_lintegral_eNorm_sub_of_eventually_eq hB hBs Jn J (C + M) (add_nonneg hC hM) hJnC hJC
      (fun n x => (norm_sub_le _ _).trans (by
        rw [add_mul]
        exact add_le_add (hJbd C hC (fderiv ℝ (gn n)) (hDn n) x) (hJbd M hM (fderiv ℝ g) hD x)))
      (fun x => (hLim (u x)).mono fun _ hx => congrArg (fun T => T.comp (Du x)) hx.2)
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) (Ω := Ω)
    (IntegrableOn.locallyIntegrableOn hGi) (fun v =>
      IntegrableOn.locallyIntegrableOn ((ContinuousLinearMap.apply ℝ G v).integrable_comp hJi))
    hn htG htJ

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_contDiff_comp_of_quadratic_growth
