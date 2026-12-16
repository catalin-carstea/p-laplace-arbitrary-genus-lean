import WolffBoundaryForcingData
import WolffInteriorForcingPatch
import WolffFlattenedCutoffRead

noncomputable section

open Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The local geometric alternatives for a relatively compact forcing
window. It lies inside the source domain or straightens its boundary. -/
def ForcingPatchPlacement (U Ω : Opens E) (K : Set E) : Prop :=
  U ≤ Ω ∨ ∃ e : OpenPartialHomeomorph E E,
    K ⊆ e.source ∧ ContDiff ℝ ∞ (e : E → E) ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    (∀ q ∈ e.source, (fderiv ℝ e q).det ≠ 0) ∧
    (∀ q ∈ e.target, (fderiv ℝ e.symm q).det ≠ 0) ∧
    ∀ q ∈ U, q ∈ Ω ↔ e q ∈ wolffChartHalfPlane

/-- Localize a fixed smooth partition term and extend it on either type
of forcing window, with the same statement of support and source value. -/
theorem exists_local_forcingPatch
    {U Ω : Opens E} {K : Set E} (hK : IsCompact K) (hUK : (U : Set E) ⊆ K)
    (hPlacement : ForcingPatchPlacement U Ω K)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    ∃ (C : ℝ) (K₀ : Set E) (L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2),
      0 ≤ C ∧ IsCompact K₀ ∧ K₀ ⊆ U ∧
      (∀ u, (Wkp.value 2 (L u) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U ⊓ Ω)]
        fun q => χ q * Wkp.value 2 u q) ∧
      (∀ u, ∀ᵐ q ∂(volume : Measure E).restrict U, q ∉ K₀ → Wkp.value 2 (L u) q = 0) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (L u) ≤ C * semiclassicalWkpNormSq h 2 u := by
  rcases hPlacement with hInside | ⟨e, hKS, he, heInv, heDet, heInvDet, hFlat⟩
  · obtain ⟨A, hA, hχA, hχG, hχH⟩ := exists_H2_smooth_cutoff_bounds hχ hχc
    have hPatch := exists_interior_forcingPatch hInside hχ
      (fun _ hq => image_eq_zero_of_notMem_tsupport hq) hA
      (fun q _ => hχA q) (fun q _ => hχG q) (fun i q _ => hχH i q)
    refine Exists.elim hPatch (fun L hL => ?_)
    refine ⟨112 * A ^ 2, tsupport χ, L, by positivity, hχc, hχU, ?_, hL.2.1, hL.2.2⟩
    intro u
    exact (hL.1 u).filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show ((U ⊓ Ω : Opens E) : Set E) ⊆ U from inf_le_left)))
  · obtain ⟨ψ, hψ, hψc, hψW, hψeq⟩ :=
      exists_flattened_forcing_cutoff e U.isOpen (hUK.trans hKS) heInv hχ hχc hχU
    have hPatch := exists_boundary_forcingPatch_of_flattening e he heInv heDet heInvDet
      hK hUK hKS hFlat hψ hψc hψW
    refine Exists.elim hPatch (fun C hC => ?_)
    rcases hC with ⟨K₀, L, hC, hK₀, hK₀U, hValue, hSupp, hNorm⟩
    refine ⟨C, K₀, L, hC, hK₀, hK₀U, ?_, hSupp, hNorm⟩
    intro u
    filter_upwards [hValue u, ae_restrict_mem (U ⊓ Ω).isOpen.measurableSet] with q hq hqS
    change Wkp.value 2 (L u) q = ψ (e q) * Wkp.value 2 u q at hq
    rw [hq, hψeq q (show q ∈ U from hqS.1)]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_local_forcingPatch
