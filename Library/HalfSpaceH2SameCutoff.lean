import HalfSpaceCompactLocalHessian
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3600000 in
/-- A local H² readout of the original Dirichlet residual yields a
compactly localized H² jet with exactly the same zero trace. -/
theorem exists_halfSpace_same_cutoff_H2
    {a : ℝ} {U : Opens E} (hU : U ≤ normalHalfSpace a) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p Vol (normalHalfSpace a) p) (hu : u ∈ w1p0Submodule Vol (normalHalfSpace a) p)
    (v : Wkp Vol U 2 2)
    (hv : (Wkp.value 2 v : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value u)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : (normalHalfSpace (E := ℝ) a : Set E) ∩ tsupport η ⊆ U) :
    ∃ w : Wkp Vol (normalHalfSpace a) 2 2,
      Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2 ∧
      (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)]
        fun x => η x * W1p.value u x := by
  let H := normalHalfSpace (E := ℝ) a
  let ν := (Vol).restrict (H : Set E)
  obtain ⟨B, hB, hηB, hgB⟩ := ((hη.of_le (by simp)) : ContDiff ℝ 1 η).exists_abs_le_and_norm_gradient_le hηc
  let z := W1p.contDiffSMul η hη hB (fun x _ => hηB x) (fun x _ => hgB x) u
  have hz : z ∈ w1p0Submodule Vol H p :=
    W1p.contDiffSMul_mem_w1p0Submodule hη hB (fun x _ => hηB x) (fun x _ => hgB x) hu
  have hZv : (W1p.value z : E → ℝ) =ᵐ[ν] fun x => η x * W1p.value u x :=
    W1p.value_contDiffSMul_ae hη hB (fun x _ => hηB x) (fun x _ => hgB x) u
  have hZ₀ : ∀ᵐ x ∂ν, x ∉ tsupport η → W1p.value z x = 0 := by
    filter_upwards [hZv] with x hx h
    rw [hx, image_eq_zero_of_notMem_tsupport h, zero_mul]
  obtain ⟨v', hv'⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hη hηc v
  have hval : (Wkp.value 2 v' : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value z := by
    filter_upwards [hv', hv, ae_restrict_of_ae_restrict_of_subset hU hZv] with x x₁ x₂ x₃
    rw [x₁, x₂, x₃]
  obtain ⟨w, hw, hval'⟩ := exists_halfSpace_H2_of_compact_local_representative hU
    (isClosed_tsupport η) hSupp z hz hZ₀ v' hval
  exact ⟨w, hw, hval'.trans hZv⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_same_cutoff_H2
