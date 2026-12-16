import WolffForcingDomainRegularAt
import WolffRegularLevelDomain
import WolffLocalForcingPatch

noncomputable section

open Set TopologicalSpace Metric
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem exists_compact_forcing_window {W : Set E} (hW : IsOpen W) {q : E} (hqW : q ∈ W) :
    ∃ (U : Opens E) (K : Set E), q ∈ U ∧ IsCompact K ∧ (U : Set E) ⊆ K ∧ K ⊆ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hqW)
  have hr' : 0 < r / 2 := half_pos hr
  exact ⟨⟨ball q (r / 2), isOpen_ball⟩, closedBall q (r / 2), mem_ball_self hr',
    isCompact_closedBall _ _, ball_subset_closedBall,
    (closedBall_subset_ball (half_lt_self hr)).trans hrW⟩

/-- Place an interior or flattened forcing window compactly inside a
prescribed open part of the larger chart. -/
theorem exists_regular_forcingPatchPlacement {Ω : Opens E} {q : E}
    (hReg : ForcingDomainRegularAt Ω q) {W : Set E} (hW : IsOpen W) (hqW : q ∈ W) :
    ∃ (U : Opens E) (K : Set E), q ∈ U ∧ IsCompact K ∧ (U : Set E) ⊆ K ∧
      K ⊆ W ∧ ForcingPatchPlacement U Ω K := by
  rcases hReg with hqΩ | ⟨V, g, i, hqV, hg, hg0, hgReg, hgSign⟩
  · obtain ⟨U, K, hqU, hK, hUK, hKU⟩ := exists_compact_forcing_window
      (hW.inter Ω.isOpen) ⟨hqW, hqΩ⟩
    exact ⟨U, K, hqU, hK, hUK, hKU.trans inter_subset_left,
      Or.inl (hUK.trans (hKU.trans inter_subset_right))⟩
  · have hOpen : IsOpen (W ∩ (V : Set E)) := hW.inter V.isOpen
    obtain ⟨e, hqSrc, hSrc, _, he, heInv, heSign, heDet, heInvDet⟩ :=
      exists_regularDomain_halfPlane_chart hOpen ⟨hqW, hqV⟩
        (hg.mono inter_subset_right) hg0 i hgReg
        (fun x hx => hgSign x hx.2)
    obtain ⟨U, K, hqU, hK, hUK, hKU⟩ := exists_compact_forcing_window e.open_source hqSrc
    exact ⟨U, K, hqU, hK, hUK, hKU.trans (hSrc.trans inter_subset_left),
      Or.inr ⟨e, hKU, he, heInv, heDet, heInvDet,
        fun x hx => heSign x (hKU (hUK hx))⟩⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_regular_forcingPatchPlacement
