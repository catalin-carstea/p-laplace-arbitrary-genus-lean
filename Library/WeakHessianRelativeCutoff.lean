import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal ContDiff Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U H : Opens E}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3600000 in
/-- A compact cutoff supported relatively inside a smaller patch upgrades
the ambient W¹,² cutoff to W²,² on the half-space. The first-order
Dirichlet trace is preserved. -/
theorem exists_Wkp_two_relative_cutoff
    (hUH : U ≤ H) (v : W1p μ H 2) (hv : v ∈ w1p0Submodule μ H 2)
    (u : Wkp μ U 2 2) (hu : Wkp.firstOrder 1 u = W1p.restrictL hUH v)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηU : tsupport η ∩ (H : Set E) ⊆ U) :
    ∃ w : Wkp μ H 2 2, Wkp.firstOrder 1 w ∈ w1p0Submodule μ H 2 ∧
      (Wkp.value 2 w : E → ℝ) =ᵐ[μ.restrict (H : Set E)] fun x => η x * W1p.value v x := by
  let K := tsupport η
  obtain ⟨q, hq⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hη hηc u
  have hq₀ : ∀ᵐ x ∂μ.restrict (U : Set E), x ∉ K → Wkp.value 2 q x = 0 := by
    filter_upwards [hq] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := H)
    (isClosed_tsupport η) (fun x hx => hηU ⟨hx.2, hx.1⟩) 2 q hq₀
  have hU_meas := U.isOpen.measurableSet
  have hV : (Wkp.value 2 u : E → ℝ) =ᵐ[μ.restrict (U : Set E)] W1p.value v := by
    rw [← Wkp.value_firstOrder 1 u, hu]
    exact W1p.value_restrictL_ae hUH v
  have hq' : ∀ᵐ x ∂μ.restrict (H : Set E), x ∈ (U : Set E) →
      Wkp.value 2 q x = η x * W1p.value v x :=
    ae_restrict_of_ae ((ae_restrict_iff' hU_meas).1 (hq.trans (hV.mono fun x hx =>
      congrArg (η x * ·) hx)))
  have hwv : (Wkp.value 2 w : E → ℝ) =ᵐ[μ.restrict (H : Set E)] fun x => η x * W1p.value v x := by
    filter_upwards [hw, hq', ae_restrict_mem (μ := μ) H.isOpen.measurableSet] with x hx hqx hxH
    rw [hx]
    by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU, hqx hxU]
    · have hxK : x ∉ K := fun h => hxU (hηU ⟨h, hxH⟩)
      rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨B, hB, hηB, hgB⟩ :=
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).exists_abs_le_and_norm_gradient_le hηc)
  let w₁ := W1p.contDiffSMul η hη hB (fun x _ => hηB x) (fun x _ => hgB x) v
  have hw₁ : Wkp.firstOrder 1 w = w₁ := by
    apply W1p.ext_value
    apply Lp.ext
    rw [Wkp.value_firstOrder]
    have hval : (W1p.value w₁ : E → ℝ) =ᵐ[μ.restrict (H : Set E)] fun x => η x * W1p.value v x := by
      filter_upwards [W1p.value_contDiffSMul_ae hη hB (fun x _ => hηB x)
        (fun x _ => hgB x) v] with x hx
      exact hx
    exact hwv.trans hval.symm
  refine ⟨w, ?_, hwv⟩
  rw [hw₁]
  exact W1p.contDiffSMul_mem_w1p0Submodule hη hB (fun x _ => hηB x) (fun x _ => hgB x) hv

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_relative_cutoff
