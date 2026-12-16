import WholeSpaceScalarDifferenceBound
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import Mathlib.Topology.MetricSpace.Thickening

open Filter Set MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3500000 in
/-- An inverse-current secant estimate recovers the (L^2) weak derivative
of the missing gradient component. The bounding fields can be obtained by
even reflection of half-space Sobolev fields, so the estimate reaches
the flat face. -/
theorem exists_weakLineDerivOn_of_current_secant
    {Ω : Opens E} {a R : E → ℝ} {G : E → Prop}
    (ha : MemLp a 2 (μ.restrict (Ω : Set E))) (hR : MemLp R 2 (μ.restrict (Ω : Set E)))
    (hG : ∀ᵐ x ∂μ.restrict (Ω : Set E), G x)
    (J Q : W1p μ ⊤ 2) {A B : ℝ}
    (hsec : ∀ x ∈ Ω, G x → ∀ y ∈ Ω, G y →
      |a y - a x| ≤ A * |W1p.value J y - W1p.value J x| +
        B * |W1p.value Q y - W1p.value Q x| + ‖y - x‖ * |R x|)
    {v : E} (hv : ‖v‖ = 1) :
    ∃ D : Lp ℝ 2 (μ.restrict (Ω : Set E)), HasWeakLineDerivOn μ Ω a D v := by
  let C : ℝ≥0∞ := ‖A‖ₑ * ‖W1p.gradient J‖ₑ + ‖B‖ₑ * ‖W1p.gradient Q‖ₑ +
    eLpNorm R 2 (μ.restrict (Ω : Set E))
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.2
    ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
      ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩, hR.eLpNorm_ne_top⟩
  have hf (K : Set E) (hK : K ⊆ Ω) (hc : IsCompact K) :
      ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x => t⁻¹ * (a (x + t • v) - a x)) 2 (μ.restrict K) ≤ ENNReal.ofReal C.toReal := by
    obtain ⟨δ, hδ, hδK⟩ := hc.exists_thickening_subset_open Ω.isOpen hK
    have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < δ :=
      mem_nhdsWithin_of_mem_nhds
        (continuous_abs.continuousAt.eventually (Iio_mem_nhds (by simpa only [abs_zero] using hδ)))
    have hfr : ∃ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < δ ∧ t ≠ 0 :=
      (hsmall.and self_mem_nhdsWithin).frequently
    refine hfr.mono fun t ht => ?_
    rw [ENNReal.ofReal_toReal hC]
    let w := t • v
    let diff (f : E → ℝ) (x : E) := t⁻¹ * (f (x + w) - f x)
    have hW : ‖w‖ = |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    have hMove (x : E) (hx : x ∈ K) : x + w ∈ Ω := hδK (Metric.mem_thickening_iff.2
      ⟨x, hx, by rw [dist_eq_norm, show x + w - x = w by abel, hW]; exact ht.1⟩)
    have hG' : ∀ᵐ x ∂μ, x ∈ Ω → G x := ae_imp_of_ae_restrict hG
    have hGs : ∀ᵐ x ∂μ, x + w ∈ Ω → G (x + w) :=
      (measurePreserving_add_right μ w).quasiMeasurePreserving.ae hG'
    have hbound : ∀ᵐ x ∂μ.restrict K, |diff a x| ≤
        A * |diff (W1p.value J) x| + B * |diff (W1p.value Q) x| + |R x| := by
      filter_upwards [hG'.filter_mono (ae_mono Measure.restrict_le_self),
        hGs.filter_mono (ae_mono Measure.restrict_le_self),
        ae_restrict_mem (μ := μ) hc.measurableSet] with x hx hy hxK
      have h := hsec x (hK hxK) (hx (hK hxK)) (x + w) (hMove x hxK) (hy (hMove x hxK))
      rw [show x + w - x = w by abel, hW] at h
      have htInv : |t⁻¹| * |t| = 1 := by rw [← abs_mul, inv_mul_cancel₀ ht.2, abs_one]
      have h' := mul_le_mul_of_nonneg_left h (abs_nonneg t⁻¹)
      simp only [diff, abs_mul]
      grw [h']
      rw [show |t⁻¹| * (A * |W1p.value J (x + w) - W1p.value J x| +
          B * |W1p.value Q (x + w) - W1p.value Q x| + |t| * |R x|) =
        A * (|t⁻¹| * |W1p.value J (x + w) - W1p.value J x|) +
        B * (|t⁻¹| * |W1p.value Q (x + w) - W1p.value Q x|) + (|t⁻¹| * |t|) * |R x| by ring,
        htInv, one_mul]
    let J' := diff (W1p.value J)
    let Q' := diff (W1p.value Q)
    have hJlp : MemLp J' 2 μ := by
      have hJ : MemLp (W1p.value J : E → ℝ) 2 μ := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value J)
      exact ((hJ.comp_measurePreserving (measurePreserving_add_right μ w)).sub hJ).const_mul _
    have hQlp : MemLp Q' 2 μ := by
      have hQ : MemLp (W1p.value Q : E → ℝ) 2 μ := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value Q)
      exact ((hQ.comp_measurePreserving (measurePreserving_add_right μ w)).sub hQ).const_mul _
    have hJ := (eLpNorm_mono_measure J' (Measure.restrict_le_self : μ.restrict K ≤ μ)).trans
      (eLpNorm_scaled_shift_W12_le J hv ht.2)
    have hQ := (eLpNorm_mono_measure Q' (Measure.restrict_le_self : μ.restrict K ≤ μ)).trans
      (eLpNorm_scaled_shift_W12_le Q hv ht.2)
    have hRK := Measure.restrict_mono_set μ hK
    have hshift : AEStronglyMeasurable (fun x => a (x + w)) (μ.restrict K) := by
      have hmp := (measurePreserving_add_right μ w).restrict_preimage Ω.isOpen.measurableSet
      exact (ha.aestronglyMeasurable.comp_measurePreserving hmp).mono_measure
        (Measure.restrict_mono_set μ hMove)
    have hdiff : AEStronglyMeasurable (diff a) (μ.restrict K) :=
      (hshift.sub (ha.aestronglyMeasurable.mono_measure hRK)).const_mul _
    calc
      _ ≤ eLpNorm (fun x => A * |J' x| + B * |Q' x| + |R x|) 2 (μ.restrict K) := by
        exact eLpNorm_mono_ae_real hdiff (by simpa only [Real.norm_eq_abs] using hbound)
      _ ≤ (eLpNorm (A • fun x => ‖J' x‖) 2 (μ.restrict K) +
          eLpNorm (B • fun x => ‖Q' x‖) 2 (μ.restrict K)) + eLpNorm (fun x => ‖R x‖) 2 (μ.restrict K) := by
        simp only [Real.norm_eq_abs]
        exact (eLpNorm_add_le (f := fun x => A * |J' x| + B * |Q' x|) (g := fun x => |R x|)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
          (add_le_add (eLpNorm_add_le (f := fun x => A * |J' x|) (g := fun x => B * |Q' x|)
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)) le_rfl)
      _ ≤ C := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul,
          eLpNorm_norm J' (hJlp.restrict K).aestronglyMeasurable,
          eLpNorm_norm Q' (hQlp.restrict K).aestronglyMeasurable,
          eLpNorm_norm R (hR.mono_measure hRK).aestronglyMeasurable]
        exact add_le_add (add_le_add (mul_le_mul_right hJ _) (mul_le_mul_right hQ _))
          (eLpNorm_mono_measure R hRK)
  obtain ⟨D, _, hD⟩ := exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
    (locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)))
    v ENNReal.toReal_nonneg hf
  exact ⟨D, hD⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakLineDerivOn_of_current_secant
