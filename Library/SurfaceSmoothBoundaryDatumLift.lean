import SurfaceSmoothCollar

noncomputable section

open Filter Function Set Manifold
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Bd M)]

/-- Every intrinsic smooth boundary datum has a smooth lift supported
inside any open surface neighborhood of its boundary support. -/
theorem exists_smoothBoundaryDatum_lift_supported
    {b : Bd M → ℝ} (hb : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ b)
    {U : Set M} (hU : IsOpen U) (hBU : Subtype.val '' tsupport b ⊆ U) :
    ∃ F : M → ℝ, ContMDiff HS 𝓘(ℝ) ∞ F ∧ tsupport F ⊆ U ∧ ∀ x : Bd M, F x.val = b x := by
  classical
  obtain ⟨_, ε, e, _, _, _, hε, hsrc, hT, hzero, _⟩ :=
    exists_surfaceSmoothCollar_withDefiningFunction (M := M)
  let K : Set M := Subtype.val '' tsupport b
  have hK : IsCompact K := by
    let : CompactSpace (Bd M) :=
      isCompact_iff_compactSpace.mp (((HS).isClosed_boundary (n := ∞) (by simp)).isCompact)
    exact (isClosed_tsupport b).isCompact.image continuous_subtype_val
  have hKT : K ⊆ e.target := by
    rintro _ ⟨x, _, rfl⟩
    exact hT x.property
  have hKU : K ⊆ U ∩ e.target := subset_inter hBU hKT
  obtain ⟨W, hW, hKW, hWU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter e.open_target).mem_nhdsSet.2 hKU)
  obtain ⟨χ, hχ, _, hχsupport, hχK⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (I := HS) (n := ⊤) hW hK.isClosed hKW
  have hχts : tsupport χ ⊆ U ∩ e.target := (closure_mono hχsupport.subset).trans hWU
  let g (x : M) := b (e.symm x).1
  let F (x : M) := χ x * g x
  have hg : ContMDiffOn HS 𝓘(ℝ) ∞ g e.target :=
    hb.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn e.symm.contMDiffOn)
  have hF : ContMDiff HS 𝓘(ℝ) ∞ F := by
    intro x
    by_cases hx : x ∈ e.target
    · exact (hχ.contMDiffAt.mul ((hg x hx).contMDiffAt (e.open_target.mem_nhds hx))).contMDiffWithinAt
    · apply ContMDiffAt.contMDiffWithinAt
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχts h).2)]
        with y hy
      simp [F, hy]
  refine ⟨F, hF, tsupport_mul_subset_left.trans (hχts.trans inter_subset_left), ?_⟩
  intro x
  have hxs : (x, 0) ∈ e.source := by
    rw [hsrc]
    exact ⟨mem_univ _, TauCeti.EuclideanHalfSpace.zero_mem_normalIio hε⟩
  have heq : e.symm x.val = (x, 0) := by
    rw [← hzero x]
    exact e.left_inv hxs
  change χ x.val * b (e.symm x.val).1 = b x
  rw [heq]
  by_cases hx : b x = 0
  · rw [hx, mul_zero]
  · rw [(hχK x.val).mp ⟨x, subset_tsupport b hx, rfl⟩, one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smoothBoundaryDatum_lift_supported
