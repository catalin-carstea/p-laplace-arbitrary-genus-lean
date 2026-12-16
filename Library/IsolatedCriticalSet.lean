import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.DiscreteSubset

open Set Filter
open scoped Topology

namespace PLaplaceGenus

/-- A continuous field whose nonflat zeros are isolated has no flat
germs on a preconnected region containing a nonzero point. -/
theorem not_eventually_zero_of_isolated_nonflat
    {M V : Type*} [TopologicalSpace M] [TopologicalSpace V] [T1Space V] [Zero V]
    {D : Set M} (hD : IsPreconnected D) (F : M → V) (hF : Continuous F)
    (hiso : ∀ x ∈ D, F x = 0 → (¬ ∀ᶠ y in 𝓝 x, F y = 0) →
      ∀ᶠ y in 𝓝 x, F y = 0 → y = x)
    {x₀ : M} (hx₀ : x₀ ∈ D) (hn : F x₀ ≠ 0) :
    ∀ x ∈ D, ¬ ∀ᶠ y in 𝓝 x, F y = 0 := by
  have hZero : IsClosed {x | F x = 0} := (isClosed_singleton (x := (0 : V))).preimage hF
  let Z := {x | ∀ᶠ y in 𝓝 x, F y = 0}
  have hOpen : IsOpen Z := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hClosed : closure Z ∩ D ⊆ Z := by
    rintro x ⟨hxZ,hxD⟩
    by_contra hx
    have h₀ : F x = 0 := (closure_minimal
      (fun y hy => (show ∀ᶠ z in 𝓝 y, F z = 0 from hy).self_of_nhds)
      hZero) hxZ
    obtain ⟨y,hy,hyZ⟩ := mem_closure_iff_nhds.1 hxZ _ (hiso x hxD h₀ hx)
    have hy₀ : F y = 0 := (show ∀ᶠ z in 𝓝 y, F z = 0 from hyZ).self_of_nhds
    exact hx ((hy hy₀) ▸ hyZ)
  intro x hx hz
  exact hn (show ∀ᶠ y in 𝓝 x₀, F y = 0 from
    hD.subset_of_closure_inter_subset hOpen ⟨x,hx,hz⟩ hClosed hx₀).self_of_nhds

/-- If an isolated zero set is contained in a compact domain and all of
its zeros are interior, there are only finitely many of them. -/
theorem finite_zeroSet_of_isolated_on_compact
    {M V : Type*} [TopologicalSpace M] [TopologicalSpace V] [T1Space V] [Zero V]
    {K : Set M} (hK : IsCompact K) (F : M → V) (hF : Continuous F)
    (hiso : ∀ x ∈ K, F x = 0 → ∀ᶠ y in 𝓝 x, F y = 0 → y = x) :
    {x ∈ K | F x = 0}.Finite := by
  let Z := {x ∈ K | F x = 0}
  have hZero : IsClosed {x | F x = 0} := (isClosed_singleton (x := (0 : V))).preimage hF
  have hZ : IsCompact Z := hK.inter_right hZero
  have hdisc : IsDiscrete Z := by
    apply IsDiscrete.of_nhdsWithin
    rintro x ⟨hx,hx₀⟩
    rw [Filter.le_pure_iff]
    filter_upwards [(hiso x hx hx₀).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hZy
    exact hy hZy.2
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let _ : DiscreteTopology Z := isDiscrete_iff_discreteTopology.mp hdisc
  exact Set.finite_coe_iff.mp (finite_of_compact_of_discrete : Finite Z)

end PLaplaceGenus

#print axioms PLaplaceGenus.not_eventually_zero_of_isolated_nonflat
#print axioms PLaplaceGenus.finite_zeroSet_of_isolated_on_compact
