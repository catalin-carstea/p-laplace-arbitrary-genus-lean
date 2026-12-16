import AmbientCoordinateCutoff
import SurfaceExtensionTangent
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "EM" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
set_option maxHeartbeats 1000000 in
/-- On a neighborhood of each source point, a globally defined smooth map
on the ambient surface gives linear coordinates on all source tangent fibers. -/
theorem Data.exists_ambientCoordinatePatch (d : Data M) (x : M) :
    ∃ (F : d.Space → EM) (U : Set M), IsOpen U ∧ x ∈ U ∧
      ContMDiff (𝓡 2) (𝓡 2) ∞ F ∧
      ∀ y ∈ U, (mfderiv HS (𝓡 2) (F ∘ d.inclusion) y).IsInvertible := by
  obtain ⟨F, V, hV, hxV, hsub, hF, heq⟩ := exists_globalChartGerm (E := EM) (d.inclusion x)
  let U := d.inclusion ⁻¹' V
  refine ⟨F, U, hV.preimage d.smooth_inclusion.continuous, hxV, hF, ?_⟩
  intro y hy
  have hye : d.inclusion y ∈ V := hy
  have hEq : F =ᶠ[𝓝 (d.inclusion y)] ⇑(extChartAt (𝓡 2) (d.inclusion x)) := by
    filter_upwards [hV.mem_nhds hye] with z hz
    rw [extChartAt_coe]
    exact heq hz
  have hi : (mfderiv (𝓡 2) (𝓡 2) F (d.inclusion y)).IsInvertible := by
    rw [hEq.mfderiv_eq]
    exact isInvertible_mfderiv_extChartAt (by rw [extChartAt_source]; exact hsub hye)
  let L : EM →L[ℝ] EM := mfderiv HS (𝓡 2) (F ∘ d.inclusion) y
  have hL : Injective L := by
    dsimp [L]
    rw [mfderiv_comp y (hF.mdifferentiableAt (by simp))
      (d.smooth_inclusion.mdifferentiableAt (by simp))]
    exact hi.injective.comp (d.inclusion_mfderiv_injective y)
  have hLs : Surjective L := LinearMap.injective_iff_surjective.mp hL
  have hk : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hL
  have hs : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hLs
  change L.IsInvertible
  refine ⟨ContinuousLinearEquiv.ofBijective L hk hs, ?_⟩
  exact ContinuousLinearEquiv.coe_ofBijective L hk hs

/-- Compactness makes the ambient-coordinate patch cover finite. -/
theorem Data.exists_finiteAmbientCoordinateCover (d : Data M) :
    ∃ (s : Finset M) (F : s → d.Space → EM) (U : s → Set M),
      (∀ i, IsOpen (U i)) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      (∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (F i)) ∧
      ∀ i y, y ∈ U i → (mfderiv HS (𝓡 2) (F i ∘ d.inclusion) y).IsInvertible := by
  classical
  choose F U hU hxU hF hD using d.exists_ambientCoordinatePatch
  have hcov : (univ : Set M) ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion_of_mem x (hxU x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  refine ⟨s, F ∘ Subtype.val, U ∘ Subtype.val, fun i ↦ hU i, ?_,
    fun i ↦ hF i, fun i ↦ hD i⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his, hx'⟩ := mem_iUnion.mp hi
  exact mem_iUnion_of_mem (⟨i, his⟩ : s) hx'

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_finiteAmbientCoordinateCover
