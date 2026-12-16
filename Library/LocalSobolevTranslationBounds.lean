module

public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped NNReal ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω V : Opens E}

/-- Express the p-energy using the norm of its Lp representative. -/
theorem integral_norm_rpow_eq_norm_toLp_rpow
    {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ∞) {f : α → F} (hf : MemLp f p ν) :
    (∫ x, ‖f x‖ ^ p.toReal ∂ν) = ‖hf.toLp f‖ ^ p.toReal := by
  rw [Lp.norm_toLp, show (eLpNorm f p ν).toReal = lpNorm f p ν from rfl,
    lpNorm_eq_integral_norm_rpow_toReal hp₀ hpTop hf.aestronglyMeasurable,
    ← Real.rpow_mul (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
    inv_mul_cancel₀ (ENNReal.toReal_pos hp₀ hpTop).ne', Real.rpow_one]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integral_norm_rpow_translate_eq
    {F : Type*} [NormedAddCommGroup F] {f : E → F} (s : ℝ) (h : E) :
    (∫ x, ‖f (x + h)‖ ^ s ∂μ) = ∫ x, ‖f x‖ ^ s ∂μ :=
  integral_add_right_eq_self (fun x => ‖f x‖ ^ s) h

set_option maxHeartbeats 4000000 in
/-- A single compact localization bounds all raw gradient energies
and all translated value difference quotients whose endpoints stay
in the localization. The constant is independent of the translation. -/
theorem exists_uniform_local_pEnergy_of_translated_value_difference
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p μ Ω (ENNReal.ofReal p)) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hVK : (V : Set E) ⊆ K) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (v : E) (t : ℝ),
      MapsTo (· + t • v) V K →
      let d := fun x => t⁻¹ * (W1p.value u (x + t • v) - W1p.value u x)
      let D := fun x => ‖W1p.gradient u x‖ + ‖W1p.gradient u (x + t • v)‖
      MemLp d (ENNReal.ofReal p) (μ.restrict (V : Set E)) ∧
      MemLp D (ENNReal.ofReal p) (μ.restrict (V : Set E)) ∧
      (∫ x in (V : Set E), |d x| ^ p ∂μ) ≤ ‖v‖ ^ p * Q ∧
      (∫ x in (V : Set E), D x ^ p ∂μ) ≤ (2 : ℝ) ^ (p + 1) * Q := by
  let P := ENNReal.ofReal p
  have hp₀ : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hpTop : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hpR : P.toReal = p := ENNReal.toReal_ofReal (by linarith)
  obtain ⟨U, hU, hG⟩ := W1p.exists_top_value_gradient_ae_eq_on_of_isCompact hpTop u hK hKΩ
  let M := ‖W1p.gradient U‖
  let Q := M ^ p
  refine ⟨Q, by positivity, fun v t hVh => ?_⟩
  intro d D
  let ν := μ.restrict (V : Set E)
  let g := (W1p.gradient U : E → E)
  let B := W1p.value (W1p.differenceQuotient le_rfl v t (Set.mapsTo_univ (· + t • v) _) U)
  have hWhole : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  have hv : MapsTo (· + t • v) V Ω := hVh.mono_right hKΩ
  have hVΩ : (V : Set E) ⊆ Ω := hVK.trans hKΩ
  have hP : MemLp g P μ := by
    simpa only [g, Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient U)
  have hB : MemLp (B : E → ℝ) P μ := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp B
  have hBs : (B : E → ℝ) =ᵐ[μ] fun x => t⁻¹ * (W1p.value U (x + t • v) - W1p.value U x) := by
    simpa only [B, Opens.coe_top, Measure.restrict_univ] using
      W1p.value_differenceQuotient_ae le_rfl v t (Set.mapsTo_univ (· + t • v) _) U
  have hShift := (measurePreserving_add_right μ (t • v)).quasiMeasurePreserving
  have hUh : ∀ᵐ x ∂μ, x + t • v ∈ K → W1p.value U (x + t • v) = W1p.value u (x + t • v) :=
    hShift.ae hU
  have hGh : ∀ᵐ x ∂μ, x + t • v ∈ K → g (x + t • v) = W1p.gradient u (x + t • v) :=
    hShift.ae hG
  have hDef : (B : E → ℝ) =ᵐ[ν] d := by
    filter_upwards [ae_restrict_of_ae hBs, ae_restrict_of_ae hU, ae_restrict_of_ae hUh,
      ae_restrict_mem (μ := μ) V.isOpen.measurableSet] with x hx hu hhu hxV
    rw [hx, hu (hVK hxV), hhu (hVh hxV)]
  have hd := (hB.restrict (V : Set E)).ae_eq hDef
  have huν : MemLp (fun x => W1p.gradient u x) P ν :=
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set _ hVΩ)
  have huhν : MemLp (fun x => W1p.gradient u (x + t • v)) P ν :=
    (Lp.memLp (W1p.gradient u)).comp_add_right_restrict_of_mapsTo hv
  have hD : MemLp D P ν := huν.norm.add huhν.norm
  refine ⟨hd, hD, ?_, ?_⟩
  · have hBI := memLp_one_iff_integrable.1 (hB.norm_rpow hp₀ hpTop)
    have hnorm := W1p.norm_value_differenceQuotient_le hpTop v t U
    have hpow : (∫ x, ‖B x‖ ^ p ∂μ) = ‖B‖ ^ p := by
      have he := integral_norm_rpow_eq_norm_toLp_rpow hp₀ hpTop hB
      rw [hpR] at he
      have hl : ‖hB.toLp (⇑B)‖ = ‖B‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        exact congrArg (fun ν' => (eLpNorm (B : E → ℝ) P ν').toReal) hWhole.symm
      rwa [hl] at he
    calc
      _ = ∫ x, ‖B x‖ ^ p ∂ν := by
        apply integral_congr_ae
        filter_upwards [hDef] with x hx
        rw [hx, Real.norm_eq_abs]
      _ ≤ ∫ x, ‖B x‖ ^ p ∂μ := by
        rw [← hpR]
        exact setIntegral_le_integral hBI (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖B‖ ^ p := hpow
      _ ≤ (‖v‖ * M) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
      _ = _ := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  · have hgI : Integrable (fun x => ‖g x‖ ^ p) μ := by
      rw [← hpR]
      exact memLp_one_iff_integrable.1 (hP.norm_rpow hp₀ hpTop)
    have hghI : Integrable (fun x => ‖g (x + t • v)‖ ^ p) μ := hgI.comp_add_right (t • v)
    have hDI : Integrable (fun x => D x ^ p) ν := by
      have hh := (memLp_one_iff_integrable.1 (hD.norm_rpow hp₀ hpTop))
      refine hh.congr (Eventually.of_forall fun x => ?_)
      change ‖D x‖ ^ P.toReal = D x ^ p
      rw [hpR, Real.norm_of_nonneg (show 0 ≤ D x from add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hQ : (∫ x, ‖g x‖ ^ p ∂μ) = Q := by
      have he := integral_norm_rpow_eq_norm_toLp_rpow hp₀ hpTop hP
      rw [hpR] at he
      have hl : ‖hP.toLp g‖ = M := by
        change ‖hP.toLp g‖ = ‖W1p.gradient U‖
        rw [Lp.norm_toLp, Lp.norm_def]
        exact congrArg (fun ν' => (eLpNorm g P ν').toReal) hWhole.symm
      rwa [hl] at he
    have hpt : ∀ᵐ x ∂ν,
        D x ^ p ≤ (2 : ℝ) ^ p * (‖g x‖ ^ p + ‖g (x + t • v)‖ ^ p) := by
      filter_upwards [ae_restrict_of_ae hG, ae_restrict_of_ae hGh,
        ae_restrict_mem (μ := μ) V.isOpen.measurableSet] with x hg₁ hg₂ hx
      dsimp [D]
      rw [← hg₁ (hVK hx), ← hg₂ (hVh hx)]
      rcases le_total ‖g x‖ ‖g (x + t • v)‖ with hy | hy
      · calc
          _ ≤ (2 * ‖g (x + t • v)‖) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = (2 : ℝ) ^ p * ‖g (x + t • v)‖ ^ p := Real.mul_rpow (by norm_num) (norm_nonneg _)
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
      · calc
          _ ≤ (2 * ‖g x‖) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = (2 : ℝ) ^ p * ‖g x‖ ^ p := Real.mul_rpow (by norm_num) (norm_nonneg _)
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ ∫ x, (2 : ℝ) ^ p * (‖g x‖ ^ p + ‖g (x + t • v)‖ ^ p) ∂ν :=
        integral_mono_ae hDI (((hgI.add hghI).restrict).const_mul ((2 : ℝ) ^ p)) hpt
      _ ≤ ∫ x, (2 : ℝ) ^ p * (‖g x‖ ^ p + ‖g (x + t • v)‖ ^ p) ∂μ :=
        setIntegral_le_integral ((hgI.add hghI).const_mul ((2 : ℝ) ^ p))
          (Eventually.of_forall fun _ => by positivity)
      _ = _ := by
        rw [integral_const_mul, integral_add hgI hghI, integral_norm_rpow_translate_eq,
          hQ, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_norm_rpow_eq_norm_toLp_rpow
#print axioms PLaplaceGenus.exists_uniform_local_pEnergy_of_translated_value_difference
