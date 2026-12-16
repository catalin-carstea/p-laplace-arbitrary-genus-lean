import FlatTangentialSobolevDerivative
import TauCeti.Analysis.Sobolev.W1p.Localization

noncomputable section

set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 170000

open Filter Set Function MeasureTheory TopologicalSpace InnerProductSpace TauCeti
open scoped ContDiff Gradient InnerProductSpace NNReal ENNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Restrict a zero-trace field to a subdomain after a smooth cutoff.
The support may cross the physical boundary shared by the two domains. -/
theorem exists_cutoff_restrict_zeroTrace {H O : Opens E} (hOH : O ≤ H)
    (dH : W1p0 volume H 2)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψO : (H : Set E) ∩ tsupport ψ ⊆ O)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ H, |ψ x| ≤ M) (hgM : ∀ x ∈ H, ‖∇ ψ x‖ ≤ M) :
    ∃ v : W1p0 volume O 2,
      (W1p.value v.val : E → ℝ) =ᵐ[volume.restrict O]
        fun x => ψ x * W1p.value dH.val x := by
  have hW := W1p.localizeL_restrictL_mem_w1p0Submodule (V := O) hψ hM hψM hgM (fun _ hx => hOH hx.1) hψO dH.property
  let v : W1p0 volume O 2 := ⟨_, hW⟩
  refine ⟨v, ?_⟩
  have hv := W1p.value_localizeL_ae (μ := volume) (p := 2) (inf_le_right : H ⊓ O ≤ O)
    hψ hM (fun x hx => hψM x hx.1) (fun x hx => hgM x hx.1)
    (fun _ hx => ⟨hOH hx.1, hx.1⟩)
    (W1p.restrictL (inf_le_left : H ⊓ O ≤ H) (dH : W1p volume H 2))
  have hOO : O ≤ H ⊓ O := fun _ hx => ⟨hOH hx, hx⟩
  have hre := ae_restrict_of_ae_restrict_of_subset hOO
    (W1p.value_restrictL_ae (inf_le_left : H ⊓ O ≤ H) (dH : W1p volume H 2))
  filter_upwards [hv, hre, ae_restrict_mem O.isOpen.measurableSet] with x hx hxr hxO
  rw [hx, indicator_of_mem (hOO hxO), hxr, smul_eq_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_cutoff_restrict_zeroTrace
