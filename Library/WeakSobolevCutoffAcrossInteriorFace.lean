import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 2500000 in
/-- Localizing a scalar Sobolev function on a smaller open set by a
smooth cutoff gives a Sobolev function on the larger open set when the
cutoff support meets the latter only inside the smaller set. The cutoff
may reach the common exterior boundary. -/
theorem exists_w1p_of_cutoff_relative_support
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω H : Opens E} (hOH : Ω ≤ H)
    (u : W1p μ Ω p) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hSupp : tsupport ψ ∩ (H : Set E) ⊆ Ω) :
    ∃ w : W1p μ H p,
      (W1p.value w : E → ℝ) =ᵐ[μ.restrict (H : Set E)] (fun x => ψ x * W1p.value u x) ∧
      (W1p.gradient w : E → E) =ᵐ[μ.restrict (H : Set E)]
        (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) := by
  let F := fun x => ψ x * W1p.value u x
  let G := fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x
  let U : Opens E := ⟨(H : Set E) ∩ (tsupport ψ)ᶜ,
    H.isOpen.inter (isClosed_tsupport ψ).isOpen_compl⟩
  have hzero (x : E) (hx : x ∉ tsupport ψ) : ψ x = 0 ∧ ∇ ψ x = 0 := by
    have he : ψ =ᶠ[𝓝 x] (0 : E → ℝ) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact ⟨he.self_of_nhds, by rw [gradient, he.fderiv_eq]; simp⟩
  have hF₀ (x : E) (hx : x ∈ U) : F x = 0 := by simp [F, (hzero x hx.2).1]
  have hG₀ (x : E) (hx : x ∈ U) : G x = 0 := by
    simp [G, (hzero x hx.2).1, (hzero x hx.2).2]
  have hW : HasWeakFDerivOn μ Ω F (fun x => innerSL ℝ (G x)) := by
    simpa only [F, G, smul_eq_mul] using (W1p.hasWeakFDerivOn u).contDiff_smul_gradient hψ
  have hU : HasWeakFDerivOn μ U F (fun x => innerSL ℝ (G x)) := by
    have h := (contDiffOn_const (c := (0 : ℝ)) : ContDiffOn ℝ 1 (fun _ : E => (0 : ℝ)) U).hasWeakFDerivOn_fderiv (μ := μ)
    refine (h.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_mem (μ := μ) U.isOpen.measurableSet] with x hx
      exact (hF₀ x hx).symm
    · filter_upwards [ae_restrict_mem (μ := μ) U.isOpen.measurableSet] with x hx
      simp [hG₀ x hx]
  have hD : HasWeakFDerivOn μ H F (fun x => innerSL ℝ (G x)) := by
    refine hasWeakFDerivOn_iff_locally.2 fun x hx => ?_
    by_cases h : x ∈ tsupport ψ
    · exact ⟨Ω, hSupp ⟨h, hx⟩, hW⟩
    · exact ⟨U, ⟨hx, h⟩, hU⟩
  obtain ⟨M, hM, hM₀, hM₁⟩ := (hψ.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_abs_le_and_norm_gradient_le hψc
  have hF₂ : MemLp F p (μ.restrict (Ω : Set E)) :=
    W1p.memLp_smul_value hψ hM (fun x _ => hM₀ x) u
  have hG₂ : MemLp G p (μ.restrict (Ω : Set E)) :=
    W1p.memLp_smul_gradient hψ hM (fun x _ => hM₀ x) (fun x _ => hM₁ x) u
  have hind (f : E → ℝ) (hf : MemLp f p (μ.restrict (Ω : Set E)))
      (hf₀ : ∀ x ∈ U, f x = 0) : MemLp f p (μ.restrict (H : Set E)) := by
    have hv : MemLp ((Ω : Set E).indicator f) p (μ.restrict (H : Set E)) := by
      rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
        Measure.restrict_restrict Ω.isOpen.measurableSet, inter_eq_left.mpr hOH]
      exact hf
    refine hv.ae_eq ?_
    filter_upwards [ae_restrict_mem (μ := μ) H.isOpen.measurableSet] with x hx
    by_cases h : x ∈ Ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hf₀ x ⟨hx, fun ht => h (hSupp ⟨ht, hx⟩)⟩]
  have hG_H : MemLp G p (μ.restrict (H : Set E)) := by
    have hg : MemLp ((Ω : Set E).indicator G) p (μ.restrict (H : Set E)) := by
      rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
        Measure.restrict_restrict Ω.isOpen.measurableSet, inter_eq_left.mpr hOH]
      exact hG₂
    refine hg.ae_eq ?_
    filter_upwards [ae_restrict_mem (μ := μ) H.isOpen.measurableSet] with x hx
    by_cases h : x ∈ Ω
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hG₀ x ⟨hx, fun ht => h (hSupp ⟨ht, hx⟩)⟩]
  have hF_H := hind F hF₂ hF₀
  let L := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  obtain ⟨w, hw, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hF_H
    (L.comp_memLp' hG_H) hD
  refine ⟨w, hw, hg.mono fun x hx => ?_⟩
  change W1p.gradient w x = (InnerProductSpace.toDual ℝ E).symm ((InnerProductSpace.toDual ℝ E) (G x)) at hx
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hx

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_w1p_of_cutoff_relative_support
