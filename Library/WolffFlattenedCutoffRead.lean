import WolffSmoothZeroExtension
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

noncomputable section

open Set Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Transport the fixed partition cutoff to flattened coordinates while
keeping its exact value on the local window and its compact support. -/
theorem exists_flattened_forcing_cutoff
    (e : OpenPartialHomeomorph E E) {U : Set E} (hU : IsOpen U) (hUS : U ⊆ e.source)
    (heInv : ContDiffOn ℝ ∞ e.symm e.target)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    ∃ χ' : E → ℝ, ContDiff ℝ ∞ χ' ∧ HasCompactSupport χ' ∧ tsupport χ' ⊆ e '' U ∧
      ∀ q ∈ U, χ' (e q) = χ q := by
  let W := e '' U
  let K := e '' tsupport χ
  have hW : IsOpen W := e.isOpen_image_of_subset_source hU hUS
  have hWt : W ⊆ e.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_source (hUS hq)
  have hK : IsCompact K := hχc.image_of_continuousOn (e.continuousOn.mono (hχU.trans hUS))
  have hKW : K ⊆ W := image_mono hχU
  let g := χ ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g W := hχ.comp_contDiffOn (heInv.mono hWt)
  have hZero (x : E) (hx : x ∈ W) (hKx : x ∉ K) : g x = 0 := by
    have hq : e.symm x ∉ tsupport χ :=
      fun h => hKx ⟨e.symm x, h, e.right_inv (hWt hx)⟩
    exact (show χ (e.symm x) = 0 from image_eq_zero_of_notMem_tsupport hq)
  obtain ⟨hs, hSupp⟩ := contDiff_indicator_of_closed_support hW hK.isClosed hKW hg hZero
  refine ⟨W.indicator g, hs, hK.of_isClosed_subset (isClosed_tsupport _) hSupp, hSupp.trans hKW, ?_⟩
  intro q hq
  rw [indicator_of_mem (mem_image_of_mem e hq)]
  exact congrArg χ (e.left_inv (hUS hq))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_flattened_forcing_cutoff
