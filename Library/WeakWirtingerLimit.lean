module

public import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped NNReal ENNReal Topology Distributions ContDiff

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

/-- The homogeneous weak conjugate Wirtinger law is closed under strong
local (L^1) convergence of the functions and vanishing local (L^1)
right-hand sides. Only an eventual weak equation is needed. -/
theorem hasWeakConjWirtingerDerivOn_zero_of_tendsto_lintegral
    {U : Opens ℂ} {g : ℂ → ℂ} {gN bN : ℕ → ℂ → ℂ}
    (hg : ContinuousOn g U)
    (hWeak : ∀ᶠ n in atTop, HasWeakConjWirtingerDerivOn CMeasure U (gN n) (bN n))
    (hG : Tendsto (fun n => ∫⁻ z in (U : Set ℂ), ‖gN n z - g z‖ₑ ∂CMeasure) atTop (𝓝 0))
    (hB : Tendsto (fun n => ∫⁻ z in (U : Set ℂ), ‖bN n z‖ₑ ∂CMeasure) atTop (𝓝 0)) :
    HasWeakConjWirtingerDerivOn CMeasure U g 0 := by
  have hgI : LocallyIntegrableOn g U CMeasure := hg.locallyIntegrableOn U.isOpen.measurableSet
  refine hasWeakConjWirtingerDerivOn_iff.2 ⟨inferInstance, hgI, locallyIntegrableOn_zero, fun φ => ?_⟩
  have h1 (v : ℂ) : Tendsto (fun n => ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • gN n z ∂CMeasure)
      atTop (𝓝 (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • g z ∂CMeasure)) := by
    obtain ⟨K, hK⟩ := (TestFunction.lineDerivCLM ℝ v φ).continuous.bounded_above_of_compact_support
      (TestFunction.lineDerivCLM ℝ v φ).hasCompactSupport
    have hdφ : ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(U, ℝ)) : ℂ → ℝ) =
        fun z => lineDeriv ℝ (φ : ℂ → ℝ) z v :=
      funext fun _ => TestFunction.lineDerivCLM_apply_of_le le_top
    rw [hdφ] at hK
    exact TauCeti.MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub (ae_of_all _ hK)
      (ae_of_all _ fun _ h => lineDeriv_of_notMem_tsupport (fun hh => h (φ.tsupport_subset hh)) v)
      (hWeak.mono fun _ h => integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ v)
      (integrable_lineDeriv_smul_of_locallyIntegrableOn hgI φ v).aestronglyMeasurable hG
  obtain ⟨K, hK⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have h2 : Tendsto (fun n => ∫ z, (φ : ℂ → ℝ) z • bN n z ∂CMeasure) atTop (𝓝 0) := by
    have h := TauCeti.MeasureTheory.tendsto_integral_smul_of_tendsto_lintegral_enorm_sub (b := (0 : ℂ → ℂ))
      (ae_of_all _ hK)
      (ae_of_all _ fun _ hx => image_eq_zero_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm)))
      (hWeak.mono fun _ hn => φ.integrable_smul hn.locallyIntegrableOn_deriv)
      (φ.integrable_smul (locallyIntegrableOn_zero (μ := CMeasure))).aestronglyMeasurable
      (by simpa only [Pi.zero_apply, sub_zero] using hB)
    simpa only [Pi.zero_apply, smul_zero, integral_zero] using h
  have hL := (h1 1).add ((h1 Complex.I).const_smul Complex.I)
  have hR := h2.const_smul (-(2 : ℂ))
  have hEq : (fun n => (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • gN n z ∂CMeasure) +
      Complex.I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z Complex.I • gN n z ∂CMeasure)) =ᶠ[atTop]
      fun n => -(2 : ℂ) • ∫ z, (φ : ℂ → ℝ) z • bN n z ∂CMeasure :=
    hWeak.mono fun n h => h.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ
  have hZero := tendsto_nhds_unique (hL.congr' hEq) hR
  simpa using hZero

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakConjWirtingerDerivOn_zero_of_tendsto_lintegral
