import SurfacePushInExtendGlue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending an open conformal density past a compact set from local extensions

`LocalDensityExtension c P y` : near `y` there is a local positive density (on an open set `W`
of the interior containing `y`) agreeing with `P` on `W ∩ V`. If this holds at every point of a
compact set `K`, a finite subcover, a smooth partition of unity subordinate to it and
`glueDensity` give an open conformal density on an open set `U ⊇ K` agreeing with `P` on
`U ∩ V` (`exists_extension_of_local`).
-/

open Set Filter Matrix TopologicalSpace Function
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- Near `y`, a local positive density on an open subset of the interior agrees with `P`. -/
def LocalDensityExtension (c : ι → RelativelyCompactSurfaceChart M) {V : Opens M}
    (P : OpenConformalDensity c V) (y : M) : Prop :=
  ∃ W : Set M, IsOpen W ∧ W ⊆ (𝓡∂ 2).interior M ∧ y ∈ W ∧ ∃ S : LocalPosDensity c W,
    ∀ i, ∀ q ∈ (c i).openDomain (W ∩ (V : Set M)), S.coeff i q = P.coeff i q

theorem localDensityExtension_of_mem {V : Opens M} (P : OpenConformalDensity c V) {y : M}
    (hy : y ∈ (V : Set M)) : LocalDensityExtension c P y :=
  ⟨V, V.isOpen, P.subset_interior, hy, P.toLocal, fun _ _ _ => rfl⟩

/-- **Extension from local extensions along a compact set.** -/
theorem exists_extension_of_local [CompactSpace M] (hA : OrientedSurfaceCover c) {V : Opens M}
    (P : OpenConformalDensity c V) {K : Set M} (hK : IsCompact K)
    (hloc : ∀ y ∈ K, LocalDensityExtension c P y) :
    ∃ U : Opens M, K ⊆ (U : Set M) ∧ ∃ Q : OpenConformalDensity c U,
      ∀ i, ∀ q ∈ (c i).openDomain ((U : Set M) ∩ (V : Set M)), Q.coeff i q = P.coeff i q := by
  choose W hWo hWi hyW S hS using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => W y.1 y.2) (fun y => hWo y.1 y.2)
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyW y hy⟩)
  let W' : t → Set M := fun k => W k.1.1 k.1.2
  have hKW : K ⊆ ⋃ k, W' k := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨⟨k, hk⟩, hyk⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) hK.isClosed W'
    (fun k => hWo _ _) hKW
  let ρ : t → M → ℝ := fun k => f k
  have hρ : ∀ k, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (ρ k) := fun k => (f k).contMDiff
  have hρ0 : ∀ k x, 0 ≤ ρ k x := fun k x => f.nonneg k x
  have hρW : ∀ k, tsupport (ρ k) ⊆ W' k := hf
  refine ⟨glueOpens hρ, fun y hy => ?_, glueDensity (W := W') (fun k => hWo _ _)
    (fun k => hWi _ _) hρ hρ0 hρW hA (fun k => S k.1.1 k.1.2), ?_⟩
  · change 0 < ∑ k, ρ k y
    have h1 := f.sum_eq_one hy
    rw [finsum_eq_sum_of_fintype] at h1
    change 0 < ∑ k, f k y
    rw [h1]; exact one_pos
  · intro i q hq
    exact glueCoeff_eq hρ0 hρW P _ (fun k i q hq => hS _ _ i q hq) hq

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_extension_of_local
