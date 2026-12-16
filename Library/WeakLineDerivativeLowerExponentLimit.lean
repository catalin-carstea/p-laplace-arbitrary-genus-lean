import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.L1Convergence

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Distributions Topology LineDeriv

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} [IsFiniteMeasure (μ.restrict (Ω : Set E))]
local notation "ν" => (Measure.restrict μ ((Ω : Opens E) : Set E))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3700000 in
/-- A uniform L² weak derivative bound survives a strong limit in a
lower Sobolev exponent on a bounded-measure patch. -/
theorem exists_weakLineDeriv_two_of_tendsto_Lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp ℝ p ν} {u : ℕ → Lp ℝ p ν}
    (hlim : Tendsto u atTop (𝓝 f)) (v : E)
    {g : ℕ → Lp ℝ 2 ν} {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ n, ‖g n‖ ≤ C)
    (hDer : ∀ n, HasWeakLineDerivOn μ Ω (u n) (g n) v) :
    ∃ d : Lp ℝ 2 ν, ‖d‖ ≤ C ∧ HasWeakLineDerivOn μ Ω f d v := by
  have hp : 1 ≤ p := Fact.out
  have hf : LocallyIntegrableOn (f : E → ℝ) Ω μ :=
    IntegrableOn.locallyIntegrableOn (((Lp.memLp f).mono_exponent hp).integrable le_rfl)
  refine exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le hf v hC fun φ => ?_
  let k := fun x => lineDeriv ℝ (φ : E → ℝ) x v
  obtain ⟨K, hK⟩ := (TestFunction.lineDerivCLM ℝ v φ).continuous.bounded_above_of_compact_support
    (TestFunction.lineDerivCLM ℝ v φ).hasCompactSupport
  have hdφ : ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : E → ℝ) = k :=
    funext fun _ => TestFunction.lineDerivCLM_apply_of_le le_top
  rw [hdφ] at hK
  have hLimL1 : Tendsto (fun n => ∫⁻ x in (Ω : Set E), ‖u n x - f x‖ₑ ∂μ) atTop (𝓝 0) :=
    tendsto_lintegral_enorm_sub_of_tendsto_Lp hlim
  have hLim := MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub
    (ae_of_all _ hK)
    (ae_of_all _ fun x hx => lineDeriv_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm)) v)
    (Eventually.of_forall fun n =>
      integrable_lineDeriv_smul_of_locallyIntegrableOn (hDer n).locallyIntegrableOn φ v)
    (integrable_lineDeriv_smul_of_locallyIntegrableOn hf φ v).aestronglyMeasurable hLimL1
  have hkRestrict (a : E → ℝ) :
      (∫ x, k x * a x ∂ν) = ∫ x, k x * a x ∂μ := by
    simpa only [k, smul_eq_mul] using
      setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := μ) (w := a) φ v
  have hBoundI (n : ℕ) : |∫ x, k x * u n x ∂ν| ≤ C * (eLpNorm (φ : E → ℝ) 2 μ).toReal := by
    rw [hkRestrict]
    have he := (hDer n).integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp only [smul_eq_mul] at he
    change (∫ x, k x * u n x ∂μ) = -(∫ x, φ x * g n x ∂μ) at he
    have hRes : (∫ x, φ x * g n x ∂ν) = ∫ x, φ x * g n x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm)), zero_mul]
    rw [he, abs_neg, ← hRes]
    let hgφ : Lp ℝ 2 ν := testFunctionLp (mu := μ) 2 φ
    have hφ := testFunctionLp_apply_ae (mu := μ) 2 φ
    have hI : (∫ x, φ x * g n x ∂ν) = inner ℝ hgφ (g n) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hφ] with x hx
      change φ x * g n x = inner ℝ (hgφ x) (g n x)
      rw [show hgφ x = φ x from hx]
      exact mul_comm _ _
    have hφnorm : ‖hgφ‖ = (eLpNorm (φ : E → ℝ) 2 μ).toReal := by
      rw [← toReal_eNorm]
      have he := enorm_testFunctionLp_eq_eLpNorm (mu := μ) 2 φ
      change ‖hgφ‖ₑ = _ at he
      exact congrArg ENNReal.toReal he
    rw [hI]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [hφnorm, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hBound n) ENNReal.toReal_nonneg)
  have hA' := hLim.abs
  simp only [smul_eq_mul] at hA'
  change Tendsto (fun n => |∫ x, k x * u n x ∂μ|) atTop (𝓝 |∫ x, k x * f x ∂μ|) at hA'
  have hAr : (fun n => |∫ x, k x * u n x ∂μ|) = fun n => |∫ x, k x * u n x ∂ν| :=
    funext fun n => congrArg abs (hkRestrict (u n)).symm
  rw [hAr, ← hkRestrict (f : E → ℝ)] at hA'
  rw [← hkRestrict]
  exact le_of_tendsto' hA' hBoundI

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakLineDeriv_two_of_tendsto_Lp
