import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Boundary circles given by periodic parametrisations index the boundary components

Pure topology.  `B` is a Hausdorff space covered by the ranges of finitely many continuous
`1`-periodic curves `β k : ℝ → B` which are injective modulo `1` and pairwise disjoint.  Then
each range is a connected component, and `k ↦ [β k 0]` is a bijection
`κ ≃ ConnectedComponents B`.
-/

open Set Function Topology

namespace PLaplaceGenus.Genus17

variable {B κ : Type*} [TopologicalSpace B] [T2Space B] [Finite κ]

omit [TopologicalSpace B] [T2Space B] in
theorem range_eq_image_Icc {β : ℝ → B} (hper : ∀ t, β (t + 1) = β t) :
    range β = β '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  have hint : ∀ n : ℤ, β (t - n) = β t := by
    intro n
    have h := (Function.Periodic.int_mul (show Function.Periodic β 1 from hper) n) (t - n)
    simpa using h.symm
  refine ⟨t - ⌊t⌋, ⟨sub_nonneg.mpr (Int.floor_le t), ?_⟩, hint ⌊t⌋⟩
  linarith [Int.lt_floor_add_one t]

omit [T2Space B] in
theorem isCompact_range_periodic {β : ℝ → B} (hβ : Continuous β)
    (hper : ∀ t, β (t + 1) = β t) : IsCompact (range β) := by
  rw [range_eq_image_Icc hper]
  exact isCompact_Icc.image hβ

variable (β : κ → ℝ → B) (hβ : ∀ k, Continuous (β k)) (hper : ∀ k t, β k (t + 1) = β k t)
  (hinj : ∀ k k' t t', β k t = β k' t' → k = k')
  (hcover : ∀ y, ∃ k t, β k t = y)

include hβ hper hinj hcover in
theorem isClopen_range : ∀ k, IsClopen (range (β k)) := by
  intro k
  have hclosed : ∀ k, IsClosed (range (β k)) :=
    fun k => (isCompact_range_periodic (hβ k) (hper k)).isClosed
  refine ⟨hclosed k, ?_⟩
  have hcompl : (range (β k))ᶜ = ⋃ k' ∈ ({k}ᶜ : Set κ), range (β k') := by
    ext y
    simp only [mem_compl_iff, mem_range, not_exists, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · intro hy
      obtain ⟨k', t', rfl⟩ := hcover y
      refine ⟨k', fun h => ?_, t', rfl⟩
      subst h
      exact hy t' rfl
    · rintro ⟨k', hk', t', rfl⟩ t ht
      exact hk' (hinj k k' t t' ht).symm
  have : IsClosed ((range (β k))ᶜ) := by
    rw [hcompl]
    exact (Set.toFinite _).isClosed_biUnion fun k' _ => hclosed k'
  exact isClosed_compl_iff.mp this

include hβ hper hinj hcover in
theorem connectedComponent_eq_range (k : κ) (t : ℝ) :
    connectedComponent (β k t) = range (β k) := by
  have hc := isClopen_range β hβ hper hinj hcover k
  apply Subset.antisymm
  · exact hc.connectedComponent_subset (mem_range_self t)
  · exact (isPreconnected_range (hβ k)).subset_connectedComponent (mem_range_self t)

include hβ hper hinj hcover in
/-- The bijection `k ↦ [β k 0]`. -/
theorem bijective_component :
    Bijective (fun k => ((β k 0 : B) : ConnectedComponents B)) := by
  constructor
  · intro k k' h
    have h' : connectedComponent (β k 0) = connectedComponent (β k' 0) :=
      ConnectedComponents.coe_eq_coe.mp h
    rw [connectedComponent_eq_range β hβ hper hinj hcover,
      connectedComponent_eq_range β hβ hper hinj hcover] at h'
    have hmem : β k' 0 ∈ range (β k) := h' ▸ mem_range_self 0
    obtain ⟨t, ht⟩ := hmem
    exact hinj k k' t 0 ht
  · intro y
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe y
    obtain ⟨k, t, rfl⟩ := hcover x
    refine ⟨k, ConnectedComponents.coe_eq_coe.mpr ?_⟩
    rw [connectedComponent_eq_range β hβ hper hinj hcover,
      connectedComponent_eq_range β hβ hper hinj hcover]

include hβ hper hinj hcover in
/-- The boundary circles index the connected components. -/
noncomputable def componentEquiv : κ ≃ ConnectedComponents B :=
  Equiv.ofBijective _ (bijective_component β hβ hper hinj hcover)

include hβ hper hinj hcover in
theorem componentEquiv_apply (k : κ) :
    componentEquiv β hβ hper hinj hcover k = ((β k 0 : B) : ConnectedComponents B) := rfl

include hβ hper hinj hcover in
theorem finite_components : Finite (ConnectedComponents B) :=
  Finite.of_equiv κ (componentEquiv β hβ hper hinj hcover)

include hβ hper hinj hcover in
theorem card_components [Fintype κ] [Fintype (ConnectedComponents B)] :
    Fintype.card (ConnectedComponents B) = Fintype.card κ :=
  (Fintype.card_congr (componentEquiv β hβ hper hinj hcover)).symm

include hβ hper hinj hcover in
/-- Each component of `B` is the range of exactly the circle indexed by it. -/
theorem mem_range_componentEquiv (k : κ) (y : B) :
    y ∈ range (β k) ↔ ((y : ConnectedComponents B)) = componentEquiv β hβ hper hinj hcover k := by
  rw [componentEquiv_apply, ConnectedComponents.coe_eq_coe,
    connectedComponent_eq_range β hβ hper hinj hcover k 0]
  constructor
  · rintro ⟨t, rfl⟩
    exact connectedComponent_eq_range β hβ hper hinj hcover k t
  · intro h
    rw [← h]
    exact mem_connectedComponent

end PLaplaceGenus.Genus17
