import GNGenericLoopsEnd

/-!
# Spines, I: merging faces by deleting part of a closed set

The combinatorial kernel of the edge-deletion route to `GNChain.P5LoopTopology`. For closed
sets `K' ⊆ K` (think: an embedded graph `K` and the subgraph `K'` left after deleting some
edges), the *faces* of `K` are the connected components of `Kᶜ`.

* `connectedComponentIn_compl_eq_of_mem_closure`: a face of `K` and every deleted point
  `p ∈ K \ K'` on its closure lie in one face of `K'`.
* `FaceAdj K K' x y`: the faces of `K` through `x` and `y` have a common deleted point
  (not in `K'`) on their closures; then `x` and `y` lie in one face of `K'`
  (`FaceAdj.connectedComponentIn_eq`, and along chains `connectedComponentIn_eq_of_faceChain`).
* `noHoles_of_faceChain`: if every face of `K` is joined by a chain of adjacent faces to a
  connected set `E ⊆ Kᶜ` with noncompact closure (the end), and every deleted point lies on the
  closure of some face, then `K'` has **no holes**. Deleting the primal edges dual to a spanning
  tree of the face-adjacency graph is the case used by the spine construction.
* `GNChain.noHoles_of_faceChain_puncturedEnd`: the same with `E` the deleted end of the
  regular compact core of the punctured double.
-/

noncomputable section
open Set Function Topology Relation
open scoped Manifold ContDiff

namespace PLaplaceGenus.GNIntegrate

variable {X : Type*} [TopologicalSpace X]

/-- A face of `K` and a point `p ∉ K'` on its closure lie in one face of `K' ⊆ K`. -/
theorem connectedComponentIn_compl_eq_of_mem_closure {K K' : Set X} (hK : K' ⊆ K) {x p : X}
    (hx : x ∉ K) (hp : p ∉ K') (hpc : p ∈ closure (connectedComponentIn Kᶜ x)) :
    connectedComponentIn K'ᶜ x = connectedComponentIn K'ᶜ p := by
  have hCK : connectedComponentIn Kᶜ x ⊆ K'ᶜ :=
    (connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr hK)
  have hpre : IsPreconnected (insert p (connectedComponentIn Kᶜ x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hpc subset_closure)
  have hsub : insert p (connectedComponentIn Kᶜ x) ⊆ connectedComponentIn K'ᶜ x :=
    hpre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset hp hCK)
  exact connectedComponentIn_eq (hsub (mem_insert _ _))

/-- Two faces of `K` (through `x` and `y`) are **adjacent across `K \ K'`** if their closures
share a point outside `K'`. -/
def FaceAdj (K K' : Set X) (x y : X) : Prop :=
  ∃ p, p ∉ K' ∧ p ∈ closure (connectedComponentIn Kᶜ x) ∧
    p ∈ closure (connectedComponentIn Kᶜ y)

theorem FaceAdj.symm {K K' : Set X} {x y : X} (h : FaceAdj K K' x y) : FaceAdj K K' y x := by
  obtain ⟨p, hp, hx, hy⟩ := h
  exact ⟨p, hp, hy, hx⟩

theorem FaceAdj.not_mem_left {K K' : Set X} {x y : X} (h : FaceAdj K K' x y) : x ∉ K := by
  intro hx
  obtain ⟨p, -, hpx, -⟩ := h
  rw [connectedComponentIn_eq_empty (by simpa using hx), closure_empty] at hpx
  exact hpx

theorem FaceAdj.not_mem_right {K K' : Set X} {x y : X} (h : FaceAdj K K' x y) : y ∉ K :=
  h.symm.not_mem_left

/-- Adjacent faces of `K` lie in one face of `K'`. -/
theorem FaceAdj.connectedComponentIn_eq {K K' : Set X} (hK : K' ⊆ K) {x y : X}
    (h : FaceAdj K K' x y) : connectedComponentIn K'ᶜ x = connectedComponentIn K'ᶜ y := by
  obtain ⟨p, hp, hpx, hpy⟩ := id h
  exact (connectedComponentIn_compl_eq_of_mem_closure hK h.not_mem_left hp hpx).trans
    (connectedComponentIn_compl_eq_of_mem_closure hK h.not_mem_right hp hpy).symm

/-- Faces of `K` joined by a chain of adjacencies lie in one face of `K'`. -/
theorem connectedComponentIn_eq_of_faceChain {K K' : Set X} (hK : K' ⊆ K) {x y : X}
    (h : ReflTransGen (FaceAdj K K') x y) :
    connectedComponentIn K'ᶜ x = connectedComponentIn K'ᶜ y := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hab.connectedComponentIn_eq hK)

/-- **No holes after deleting edges dual to a spanning tree of faces.** Let `K' ⊆ K`, and let
`E ⊆ Kᶜ` be connected with noncompact closure. If every deleted point `p ∈ K \ K'` lies on the
closure of a face of `K`, and every face of `K` is joined to `E` by a chain of faces adjacent
across `K \ K'`, then `K'` has no holes. -/
theorem noHoles_of_faceChain [T2Space X] {K K' E : Set X} (hK : K' ⊆ K)
    (hE : IsPreconnected E) (hEK : E ⊆ Kᶜ) (hEc : ¬ IsCompact (closure E))
    (hcover : ∀ p ∈ K, p ∉ K' → ∃ x ∉ K, p ∈ closure (connectedComponentIn Kᶜ x))
    (hchain : ∀ x ∉ K, ∃ y ∈ E, ReflTransGen (FaceAdj K K') x y) : NoHoles K' := by
  have hEK' : E ⊆ K'ᶜ := hEK.trans (compl_subset_compl.mpr hK)
  have key : ∀ x ∉ K, (connectedComponentIn K'ᶜ x ∩ E).Nonempty := by
    intro x hx
    obtain ⟨y, hyE, hxy⟩ := hchain x hx
    refine ⟨y, ?_, hyE⟩
    rw [connectedComponentIn_eq_of_faceChain hK hxy]
    exact mem_connectedComponentIn (hEK' hyE)
  refine noHoles_of_escape hE hEK' hEc fun x hx => ?_
  by_cases hxK : x ∈ K
  · obtain ⟨w, hw, hxw⟩ := hcover x hxK hx
    rw [← connectedComponentIn_compl_eq_of_mem_closure hK hw hx hxw]
    exact key w hw
  · exact key x hxK

/-- The case `K' = K` of `noHoles_of_faceChain`: `K` has no holes as soon as every face of `K`
meets the end. -/
theorem noHoles_of_faces_meet [T2Space X] {K E : Set X}
    (hE : IsPreconnected E) (hEK : E ⊆ Kᶜ) (hEc : ¬ IsCompact (closure E))
    (h : ∀ x ∉ K, (connectedComponentIn Kᶜ x ∩ E).Nonempty) : NoHoles K :=
  noHoles_of_escape hE hEK hEc h

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **Face chains to the punctured end.** There is a regular compact core `D.core` of the
punctured double such that for `K' ⊆ K ⊆ D.core`: if every deleted point lies on the closure of a
face of `K` and every face of `K` is joined, by faces adjacent across `K \ K'`, to a point
outside the core, then `K'` has no holes. -/
theorem noHoles_of_faceChain_puncturedEnd (d : Data M) (b : Boundary M) :
    ∃ D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)},
      IsCompact D.core ∧ ConnectedSpace D.core ∧ range (front d) ⊆ D.core ∧
      ∀ K K' : Set (Punctured d b), K' ⊆ K → K ⊆ range D.includeCore →
        (∀ p ∈ K, p ∉ K' → ∃ x ∉ K, p ∈ closure (connectedComponentIn Kᶜ x)) →
        (∀ x ∉ K, ∃ y, y ∉ range D.includeCore ∧ ReflTransGen (FaceAdj K K') x y) →
        NoHoles K' := by
  obtain ⟨D, -, hcpt, hconn, hfront, -, -, -, -, -, -, hEconn, hEc⟩ :=
    exists_regularCompactCore_of_puncturedDouble d b
  refine ⟨D, hcpt, hconn, hfront, fun K K' hK hKD hcover hchain => ?_⟩
  exact noHoles_of_faceChain hK hEconn.isPreconnected (compl_subset_compl.mpr hKD) hEc hcover
    fun x hx => (hchain x hx).imp fun _ hy => ⟨hy.1, hy.2⟩

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.connectedComponentIn_compl_eq_of_mem_closure
#print axioms PLaplaceGenus.GNIntegrate.FaceAdj.symm
#print axioms PLaplaceGenus.GNIntegrate.FaceAdj.not_mem_left
#print axioms PLaplaceGenus.GNIntegrate.FaceAdj.not_mem_right
#print axioms PLaplaceGenus.GNIntegrate.FaceAdj.connectedComponentIn_eq
#print axioms PLaplaceGenus.GNIntegrate.connectedComponentIn_eq_of_faceChain
#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_faceChain
#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_faces_meet
#print axioms PLaplaceGenus.GNIntegrate.GNChain.noHoles_of_faceChain_puncturedEnd
