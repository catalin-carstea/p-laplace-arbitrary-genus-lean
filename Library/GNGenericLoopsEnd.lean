import GNGenericLoops
import PuncturedDoubleRegularCore

/-!
# Generic loops, III: `NoHoles` from escaping to the punctured end

A compact set `K` has no holes as soon as every point outside `K` is joined, inside `Kᶜ`, to a
fixed connected set `E ⊆ Kᶜ` whose closure is not compact (`noHoles_of_escape`). On the punctured
double, `E` can be the deleted end `(range D.includeCore)ᶜ` of the regular compact core, so for
`K` inside the core, `NoHoles K` reduces to: *every point off `K` escapes to the end avoiding `K`*
(`GNChain.noHoles_of_escape_puncturedEnd`).

Conversely, holes of a closed set survive in every superset with empty interior
(`not_noHoles_of_subset`), so the union of the loop pieces must itself have no holes: there is no
freedom in choosing the Runge set beyond the loops.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus.GNIntegrate

variable {X : Type*} [TopologicalSpace X]

/-- **Holes and the end.** If `E ⊆ Kᶜ` is connected with noncompact closure and every component
of `Kᶜ` meets `E`, then `K` has no holes. -/
theorem noHoles_of_escape [T2Space X] {K E : Set X} (hE : IsPreconnected E)
    (hEK : E ⊆ Kᶜ) (hEc : ¬ IsCompact (closure E))
    (h : ∀ x ∉ K, (connectedComponentIn Kᶜ x ∩ E).Nonempty) : NoHoles K := by
  intro x hx hc
  obtain ⟨y, hyC, hyE⟩ := h x hx
  have hCy : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y :=
    connectedComponentIn_eq hyC
  have hEC : E ⊆ connectedComponentIn Kᶜ x := by
    rw [hCy]
    exact hE.subset_connectedComponentIn hyE hEK
  exact hEc (hc.of_isClosed_subset isClosed_closure (closure_mono hEC))

/-- `NoHoles` from paths: every point off `K` is joined by a path avoiding `K` to a point of
a connected set `E ⊆ Kᶜ` with noncompact closure. -/
theorem noHoles_of_path_escape [T2Space X] {K E : Set X} (hE : IsPreconnected E)
    (hEK : E ⊆ Kᶜ) (hEc : ¬ IsCompact (closure E))
    (h : ∀ x ∉ K, ∃ y ∈ E, ∃ γ : Path x y, range γ ⊆ Kᶜ) : NoHoles K := by
  refine noHoles_of_escape hE hEK hEc fun x hx => ?_
  obtain ⟨y, hyE, γ, hγ⟩ := h x hx
  refine ⟨y, ?_, hyE⟩
  have hpc : IsPreconnected (range γ) := (isConnected_range γ.continuous).isPreconnected
  exact hpc.subset_connectedComponentIn ⟨0, γ.source⟩ hγ ⟨1, γ.target⟩

/-- **Holes cannot be filled without interior.** If the closed set `K` has a hole, then so does
every `K' ⊇ K` with empty interior. Hence the Runge set of P5, which must have empty interior
(`GNGenericLoopsInterior`), has no holes only if the union of the loop pieces itself has none. -/
theorem not_noHoles_of_subset [LocallyConnectedSpace X] {K K' : Set X} (hKc : IsClosed K)
    (hKK' : K ⊆ K') (hint : interior K' = ∅) (hK : ¬ NoHoles K) : ¬ NoHoles K' := by
  intro hK'
  apply hK
  intro x hx hc
  have hCo : IsOpen (connectedComponentIn Kᶜ x) := hKc.isOpen_compl.connectedComponentIn
  have hnot : ¬ connectedComponentIn Kᶜ x ⊆ K' := by
    intro hsub
    have := interior_maximal hsub hCo
    rw [hint] at this
    exact this (mem_connectedComponentIn hx)
  obtain ⟨y, hyC, hyK'⟩ := not_subset.mp hnot
  have hsub : connectedComponentIn K'ᶜ y ⊆ connectedComponentIn Kᶜ x := by
    rw [connectedComponentIn_eq hyC]
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr hKK')
  exact hK' y hyK' (hc.of_isClosed_subset isClosed_closure (closure_mono hsub))

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **`NoHoles` on the punctured double via the deleted end.** There is a regular compact core
`D.core` of the punctured double such that every `K` inside the core in which each point off
`K` is joined, avoiding `K`, to a point outside the core, has no holes. -/
theorem noHoles_of_escape_puncturedEnd (d : Data M) (b : Boundary M) :
    ∃ D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)},
      IsCompact D.core ∧ ConnectedSpace D.core ∧ range (front d) ⊆ D.core ∧
      ∀ K : Set (Punctured d b), K ⊆ range D.includeCore →
        (∀ x : Punctured d b, x ∉ K → ∃ y : Punctured d b, y ∉ range D.includeCore ∧
          ∃ γ : Path x y, range γ ⊆ Kᶜ) → NoHoles K := by
  obtain ⟨D, -, hcpt, hconn, hfront, -, -, -, -, -, -, hEconn, hEc⟩ :=
    exists_regularCompactCore_of_puncturedDouble d b
  refine ⟨D, hcpt, hconn, hfront, fun K hK h => ?_⟩
  have : T2Space (Punctured d b) := inferInstance
  exact noHoles_of_path_escape hEconn.isPreconnected (compl_subset_compl.mpr hK) hEc
    fun x hx => (h x hx).imp fun _ hy => ⟨hy.1, hy.2⟩

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_escape
#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_path_escape
#print axioms PLaplaceGenus.GNIntegrate.not_noHoles_of_subset
#print axioms PLaplaceGenus.GNIntegrate.GNChain.noHoles_of_escape_puncturedEnd
