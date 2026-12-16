import FlatTangentialSobolevDerivative
import TauCeti.Analysis.Sobolev.W1p.Localization

noncomputable section

set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 170000

open Filter Set Function MeasureTheory TopologicalSpace InnerProductSpace TauCeti
open scoped ContDiff Gradient InnerProductSpace NNReal ENNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Transfer a global tangential derivative to the physical chart window where
the localized global solution has the original value. -/
theorem exists_restrict_weakTangentialDerivative
    {Ω H V : Opens E} (hO : Ω ⊓ V ≤ H) {w : E}
    (u : W1p volume Ω 2) (uH dH : W1p0 volume H 2)
    (hAgree : (W1p.value (uH : W1p volume H 2) : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)]
      (W1p.value u : E → ℝ))
    (hdH : HasWeakLineDerivOn volume H (W1p.value (uH : W1p volume H 2))
      (W1p.value (dH : W1p volume H 2)) w) :
    ∃ d : W1p volume (Ω ⊓ V) 2,
      (W1p.value d : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)]
        (W1p.value (dH : W1p volume H 2) : E → ℝ) ∧
      HasWeakLineDerivOn volume (Ω ⊓ V)
        (W1p.value (W1p.restrictL (inf_le_left : Ω ⊓ V ≤ Ω) u)) (W1p.value d) w := by
  let d : W1p volume (Ω ⊓ V) 2 := W1p.restrictL hO (dH : W1p volume H 2)
  have hD := W1p.value_restrictL_ae hO (dH : W1p volume H 2)
  have hU := W1p.value_restrictL_ae (inf_le_left : Ω ⊓ V ≤ Ω) u
  exact ⟨d, hD, ((hdH.mono hO).congr_ae (hAgree.trans hU.symm)).congr_ae_deriv hD.symm⟩

/-- Cutoffs of a field restricted from the global zero-trace half-space have zero
trace in an agreeing smaller chart. No support condition is imposed on the
unrestricted global field. -/
theorem exists_cutoff_zeroTrace_of_global_agreement {Ω H V : Opens E}
    (hgeom : (Ω : Set E) ∩ V = (H : Set E) ∩ V)
    (d : W1p volume (Ω ⊓ V) 2) (dH : W1p0 volume H 2)
    (hD : (W1p.value d : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)]
      (W1p.value (dH : W1p volume H 2) : E → ℝ))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψS : tsupport ψ ⊆ V)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x ∈ H, |ψ x| ≤ M) (hgM : ∀ x ∈ H, ‖∇ ψ x‖ ≤ M) :
    ∃ v : W1p0 volume (Ω ⊓ V) 2,
      (W1p.value (v : W1p volume (Ω ⊓ V) 2) : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)]
        fun x => ψ x * W1p.value d x := by
  let O := Ω ⊓ V
  have hOH : O ≤ H := fun x hx => (show x ∈ (H : Set E) ∩ V from hgeom ▸ hx).1
  have hOψ : (O : Set E) ∩ tsupport ψ ⊆ H := fun _ hx => hOH hx.1
  have hHψ : (H : Set E) ∩ tsupport ψ ⊆ O := fun x hx =>
    show x ∈ (Ω : Set E) ∩ V from hgeom.symm ▸ (show x ∈ (H : Set E) ∩ V from ⟨hx.1, hψS hx.2⟩)
  have hW := W1p.localizeL_restrictL_mem_w1p0Submodule (V := O) hψ hM hψM hgM hOψ hHψ dH.property
  let v : W1p0 volume O 2 := ⟨_, hW⟩
  refine ⟨v, ?_⟩
  have hv := W1p.value_localizeL_ae (μ := volume) (p := 2) (inf_le_right : H ⊓ O ≤ O)
    hψ hM (fun x hx => hψM x hx.1) (fun x hx => hgM x hx.1)
    (fun _ hx => ⟨hOψ hx, hx.1⟩)
    (W1p.restrictL (inf_le_left : H ⊓ O ≤ H) (dH : W1p volume H 2))
  have hOO : O ≤ H ⊓ O := fun _ hx => ⟨hOH hx, hx⟩
  have hre := ae_restrict_of_ae_restrict_of_subset hOO
    (W1p.value_restrictL_ae (inf_le_left : H ⊓ O ≤ H) (dH : W1p volume H 2))
  filter_upwards [hv, hre, hD, ae_restrict_mem O.isOpen.measurableSet] with x hx hxr hxd hxO
  rw [hx, indicator_of_mem (hOO hxO), hxr, hxd, smul_eq_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_restrict_weakTangentialDerivative
#print axioms PLaplaceGenus.exists_cutoff_zeroTrace_of_global_agreement
