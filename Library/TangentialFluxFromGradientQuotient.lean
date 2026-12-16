import VectorLineDifferenceCriterion
import LocalSobolevTranslationBounds

open Filter Set MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal Topology InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U Ω : Opens E}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3300000 in
/-- A Lipschitz regularized flux with a linear spatial secant bound
inherits the tangential L² weak derivative of the potential's gradient. -/
theorem exists_weakTangentialFlux_two_of_gradient_difference
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {v : E} (hv : ‖v‖ = 1) (hU : U ≤ Ω)
    (hshift : ∀ t : ℝ, MapsTo (· + t • v) Ω Ω)
    {a J : E → E}
    (ha : MemLp a 2 (μ.restrict (Ω : Set E))) (hJ : MemLp J 2 (μ.restrict (Ω : Set E)))
    {K C : ℝ}
    (hDiff : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (fun x => t⁻¹ • (a (x + t • v) - a x)) 2 (μ.restrict (U : Set E)) ≤ ENNReal.ofReal K)
    (hGrowth : ∀ x ∈ Ω, ∀ y ∈ Ω,
      ‖J y - J x‖ ≤ C * (‖a y - a x‖ + ‖y - x‖ * (‖a x‖ + ‖a y‖))) :
    ∃ T : E → E, HasWeakLineDerivOn μ U J T v ∧ MemLp T 2 (μ.restrict (U : Set E)) := by
  let P : ℝ≥0∞ := ‖C‖ₑ * (ENNReal.ofReal K + 2 * eLpNorm a 2 (μ.restrict (Ω : Set E)))
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top eNorm_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by simp) ha.eLpNorm_ne_top⟩)
  have hν : μ.restrict (U : Set E) ≤ μ.restrict (Ω : Set E) := Measure.restrict_mono_set μ hU
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => t⁻¹ • (J (x + t • v) - J x)) (μ.restrict (U : Set E)) ∧
      eLpNorm (fun x => t⁻¹ • (J (x + t • v) - J x)) 2 (μ.restrict (U : Set E)) ≤ ENNReal.ofReal P.toReal := by
    filter_upwards [hDiff, self_mem_nhdsWithin] with t ht hpos
    have ht₀ : 0 < t := hpos
    let w := t • v
    let D := fun x => t⁻¹ • (a (x + w) - a x)
    let F := fun x => t⁻¹ • (J (x + w) - J x)
    let R := fun x => ‖a x‖ + ‖a (x + w)‖
    have hW := ha.comp_add_right_restrict_of_mapsTo (hshift t)
    have hJw := hJ.comp_add_right_restrict_of_mapsTo (hshift t)
    have hFa : AEStronglyMeasurable F (μ.restrict (U : Set E)) :=
      (((hJw.sub hJ).const_smul t⁻¹).mono_measure hν).aestronglyMeasurable
    have hDa : AEStronglyMeasurable D (μ.restrict (U : Set E)) :=
      (((hW.sub ha).const_smul t⁻¹).mono_measure hν).aestronglyMeasurable
    refine ⟨hFa, ?_⟩
    rw [ENNReal.ofReal_toReal hP]
    have hb : ∀ᵐ x ∂μ.restrict (U : Set E), ‖F x‖ ≤ C * (‖D x‖ + R x) := by
      filter_upwards [ae_restrict_mem (μ := μ) U.isOpen.measurableSet] with x hx
      have h := hGrowth x (hU hx) (x + w) (hshift t (hU hx))
      rw [show x + w - x = w by abel, show ‖w‖ = t by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht₀]] at h
      have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht₀.le)
      change ‖t⁻¹ • (J (x + w) - J x)‖ ≤ C * (‖t⁻¹ • (a (x + w) - a x)‖ + R x)
      simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht₀.le)]
      have hti : t⁻¹ * t = 1 := inv_mul_cancel₀ ht₀.ne'
      change t⁻¹ * ‖J (x + w) - J x‖ ≤ t⁻¹ * (C * (‖a (x + w) - a x‖ + t * R x)) at hmul
      refine hmul.trans_eq ?_
      rw [show t⁻¹ * (C * (‖a (x + w) - a x‖ + t * R x)) =
        C * (t⁻¹ * ‖a (x + w) - a x‖ + (t⁻¹ * t) * R x) by ring, hti, one_mul]
    have hRbound : eLpNorm R 2 (μ.restrict (U : Set E)) ≤ 2 * eLpNorm a 2 (μ.restrict (Ω : Set E)) := by
      have hMp := ((measurePreserving_add_right μ w).restrict_preimage Ω.isOpen.measurableSet)
      have hsub : (Ω : Set E) ⊆ (· + w) ⁻¹' (Ω : Set E) := hshift t
      have hA : eLpNorm (fun x => a (x + w)) 2 (μ.restrict (Ω : Set E)) ≤
          eLpNorm a 2 (μ.restrict (Ω : Set E)) :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hsub)).trans_eq
          (eLpNorm_comp_measurePreserving ha.aestronglyMeasurable hMp)
      apply (eLpNorm_mono_measure R hν).trans
      calc
        _ ≤ eLpNorm (fun x => ‖a x‖) 2 (μ.restrict (Ω : Set E)) +
            eLpNorm (fun x => ‖a (x + w)‖) 2 (μ.restrict (Ω : Set E)) :=
          eLpNorm_add_le (by norm_num)
        _ ≤ _ := by
          rw [eLpNorm_norm a ha.aestronglyMeasurable,
            eLpNorm_norm (fun x => a (x + w)) hW.aestronglyMeasurable, two_mul]
          exact add_le_add le_rfl hA
    calc
      _ ≤ eLpNorm (C • fun x => ‖D x‖ + R x) 2 (μ.restrict (U : Set E)) :=
        eLpNorm_mono_ae_real hFa hb
      _ ≤ P := by
        rw [eLpNorm_const_smul]
        apply mul_le_mul_right
        exact (eLpNorm_add_le (f := fun x => ‖D x‖) (g := R) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
          (by rw [eLpNorm_norm D hDa]; exact add_le_add ht hRbound)
  have hf := hSmall.frequently.filter_mono
    (nhdsWithin_mono (0 : ℝ) (show Ioi 0 ⊆ ({0} : Set ℝ)ᶜ from fun _ hx => hx.ne'))
  obtain ⟨T, hT, hT₂⟩ := exists_hasWeakLineDerivOn_memLp_of_vector_difference_quotient_bound
    v e (hJ.mono_measure hν) ENNReal.toReal_nonneg hf
  exact ⟨T, hT, hT₂⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakTangentialFlux_two_of_gradient_difference
