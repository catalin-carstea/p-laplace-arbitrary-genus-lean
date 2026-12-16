import GNSpineSidesGraph

/-!
# Spines, VI: deleting edges dual to a spanning tree of faces

Let `G` be an embedded smooth graph with finitely many edges and `S` a set of edges to keep.
The faces of `G` are the components of the complement of `G.support`; deleting the edges outside
`S` merges faces adjacent across them. This file removes the covering hypothesis of
`noHoles_of_faceChain` for graphs: every deleted point, interior or end point of a deleted edge,
joins a face of `G` inside the complement of the kept edges (`EmbeddedSmoothGraph.cover_deleted`).

* `EmbeddedSmoothGraph.noHoles_of_dualChain`: the union of the kept edges has no holes as soon as
  every face of `G` is joined to a connected set `E` with noncompact closure by a chain of faces
  adjacent across deleted points.
* `EmbeddedSmoothGraph.IsWalkPiece.range_eq`: a walk piece has the range of its edge.
* `GNChain.p5LoopTopology_of_graph_dualChain`: **the graph form of the remaining premise.** There
  is a regular compact core such that `P5LoopTopology` holds as soon as there are an embedded
  smooth graph inside the core and generating walks along it with private edges, such that every
  face of the graph chains to the end across edges used by no walk.
-/

noncomputable section
open Set Function Topology TauCeti Relation
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

variable {X : Type*} [TopologicalSpace X]

/-- A point `p ∉ K'` on the closure of a connected set `A ⊆ K'ᶜ` lies in the component of `K'ᶜ`
containing `A`. -/
theorem connectedComponentIn_eq_of_mem_closure_preconnected {K' A : Set X} {p a : X}
    (hA : IsPreconnected A) (hAK : A ⊆ K'ᶜ) (ha : a ∈ A) (hp : p ∉ K') (hpA : p ∈ closure A) :
    connectedComponentIn K'ᶜ a = connectedComponentIn K'ᶜ p := by
  have hpre : IsPreconnected (insert p A) :=
    hA.subset_closure (subset_insert _ _) (insert_subset hpA subset_closure)
  have hsub := hpre.subset_connectedComponentIn (mem_insert_of_mem _ ha) (insert_subset hp hAK)
  exact connectedComponentIn_eq (hsub (mem_insert _ _))

/-- `noHoles_of_faceChain` with the covering hypothesis stated through components of `K'ᶜ`. -/
theorem noHoles_of_faceChain' [T2Space X] {K K' E : Set X} (hK : K' ⊆ K)
    (hE : IsPreconnected E) (hEK : E ⊆ Kᶜ) (hEc : ¬ IsCompact (closure E))
    (hcover : ∀ p ∈ K, p ∉ K' → ∃ x ∉ K, connectedComponentIn K'ᶜ p = connectedComponentIn K'ᶜ x)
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
    rw [hxw]
    exact key w hw
  · exact key x hxK

namespace EmbeddedSmoothGraph

variable [T2Space X] [ChartedSpace EM X] [IsManifold I₂ ∞ X] (G : EmbeddedSmoothGraph X)

/-- The union of the edges in `S`. -/
def keptSupport (S : Set G.Ed) : Set X := ⋃ e ∈ S, range (G.arc e)

omit [T2Space X] [IsManifold I₂ ∞ X] in
theorem keptSupport_subset (S : Set G.Ed) : G.keptSupport S ⊆ G.support :=
  iUnion₂_subset fun e _ => subset_iUnion (fun e => range (G.arc e)) e

omit [T2Space X] [IsManifold I₂ ∞ X] in
/-- Interior points of a deleted edge are not kept. -/
theorem extend_not_mem_keptSupport {S : Set G.Ed} {e : G.Ed} (he : e ∉ S) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : (G.arc e).extend s ∉ G.keptSupport S := by
  intro h
  obtain ⟨e', he', t, ht⟩ := mem_iUnion₂.mp h
  rw [← Path.extend_extends'] at ht
  obtain ⟨rfl, -⟩ := G.embedded e s hs e' t t.2 ht
  exact he he'

/-- **Deleted points join faces.** Every point of `G.support` outside the kept edges lies, in
the complement of the kept edges, in the component of some face of `G`. -/
theorem cover_deleted [Finite G.Ed] (S : Set G.Ed) :
    ∀ p ∈ G.support, p ∉ G.keptSupport S → ∃ x ∉ G.support,
      connectedComponentIn (G.keptSupport S)ᶜ p = connectedComponentIn (G.keptSupport S)ᶜ x := by
  intro p hp hpK
  obtain ⟨e, hpe⟩ := mem_iUnion.mp hp
  have he : e ∉ S := fun he => hpK (mem_iUnion₂.mpr ⟨e, he, hpe⟩)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  -- the open edge is a connected set of deleted points with `p` on its closure
  let A := (G.arc e).extend '' Ioo 0 1
  have hA : IsPreconnected A :=
    isPreconnected_Ioo.image _ (G.arc e).continuous_extend.continuousOn
  have hAK : A ⊆ (G.keptSupport S)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact G.extend_not_mem_keptSupport he hs
  have hpA : p ∈ closure A := by
    rw [← (G.arc e).image_extend_of_subset subset_rfl] at hpe
    obtain ⟨t, ht, rfl⟩ := hpe
    have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ht
    exact image_closure_subset_closure_image (G.arc e).continuous_extend ⟨t, hcl, rfl⟩
  have h1 := connectedComponentIn_eq_of_mem_closure_preconnected hA hAK
    ⟨1 / 2, hhalf, rfl⟩ hpK hpA
  obtain ⟨x, hx, hax⟩ := G.exists_face_of_mem_edge e hhalf
  refine ⟨x, hx, h1.symm.trans ?_⟩
  exact (connectedComponentIn_compl_eq_of_mem_closure (G.keptSupport_subset S) hx
    (G.extend_not_mem_keptSupport he hhalf) hax).symm

/-- **No holes after deleting edges dual to a spanning tree of faces.** -/
theorem noHoles_of_dualChain [Finite G.Ed] (S : Set G.Ed) {E : Set X} (hE : IsPreconnected E)
    (hEK : E ⊆ G.supportᶜ) (hEc : ¬ IsCompact (closure E))
    (hchain : ∀ x ∉ G.support, ∃ y ∈ E,
      ReflTransGen (FaceAdj G.support (G.keptSupport S)) x y) :
    NoHoles (G.keptSupport S) :=
  noHoles_of_faceChain' (G.keptSupport_subset S) hE hEK hEc (G.cover_deleted S) hchain

omit [T2Space X] [IsManifold I₂ ∞ X] in
/-- A walk piece has the range of its edge. -/
theorem IsWalkPiece.range_eq {x y : X} {q : Path x y} {e : G.Ed} {r : Bool}
    (h : G.IsWalkPiece q e r) : range q = range (G.arc e) := by
  rw [← q.image_extend_of_subset subset_rfl, ← (G.arc e).image_extend_of_subset subset_rfl]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨edgeParam r t, edgeParam_mem_Icc r ht, (h t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨edgeParam r t, edgeParam_mem_Icc r ht, ?_⟩
    rw [h]
    congr 1
    cases r <;> simp [edgeParam]

end EmbeddedSmoothGraph

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **The graph form of the loop topology of P5.** There is a regular compact core `D.core` of
the punctured double such that `P5LoopTopology d b` follows from: an embedded smooth graph `G`
with finitely many edges inside the core; generating based loops which are walks along `G`, each
owning a private edge run forwards; and a chain, from every face of `G` to the end, of faces
adjacent across points of edges used by no walk. -/
theorem p5LoopTopology_of_graph_dualChain (d : Data M) (b : Boundary M) :
    ∃ D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)},
      IsCompact D.core ∧ ConnectedSpace D.core ∧ range (front d) ⊆ D.core ∧
      ∀ (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed], G.support ⊆ range D.includeCore →
      ∀ (o : Punctured d b) (ι : Type v) [Fintype ι] (n : ι → ℕ)
        (z : ∀ i, Fin (n i + 1) → Punctured d b)
        (h₀ : ∀ i, z i 0 = o) (h₁ : ∀ i, z i (Fin.last (n i)) = o)
        (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
        (edge : ∀ i, Fin (n i) → G.Ed) (rev : ∀ i, Fin (n i) → Bool),
        (∀ i k, G.IsWalkPiece (Q i k) (edge i k) (rev i k)) →
        Subgroup.closure (range (fun i => FundamentalGroup.fromPath
          ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤ →
        ∀ (c : ∀ i, Fin (n i)), (∀ i, rev i (c i) = false) →
        (∀ i j k, edge j k = edge i (c i) → (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩) →
        (∀ x ∉ G.support, ∃ y, y ∉ range D.includeCore ∧
          ReflTransGen (FaceAdj G.support (G.keptSupport {e | ∃ i k, edge i k = e})) x y) →
        P5LoopTopology d b := by
  obtain ⟨D, -, hcpt, hconn, hfront, -, -, -, -, -, -, hEconn, hEc⟩ :=
    exists_regularCompactCore_of_puncturedDouble d b
  refine ⟨D, hcpt, hconn, hfront, ?_⟩
  intro G _ hGD o ι _ n z h₀ h₁ Q edge rev hwalk hgen c hfwd huse hchain
  have hunion : (⋃ i, ⋃ k, range (Q i k)) = G.keptSupport {e | ∃ i k, edge i k = e} := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => iUnion_subset fun k => ?_
      rw [(hwalk i k).range_eq]
      exact subset_iUnion₂_of_subset (edge i k) ⟨i, k, rfl⟩ subset_rfl
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨i, k, rfl⟩ := he
      rw [← (hwalk i k).range_eq]
      exact subset_iUnion_of_subset i (subset_iUnion (fun k => range (Q i k)) k)
  have hholes : NoHoles (⋃ i, ⋃ k, range (Q i k)) := by
    rw [hunion]
    exact G.noHoles_of_dualChain _ hEconn.isPreconnected (compl_subset_compl.mpr hGD) hEc
      fun x hx => (hchain x hx).imp fun _ hy => ⟨hy.1, hy.2⟩
  exact p5LoopTopology_of_graph d b G o ι n z h₀ h₁ Q edge rev hwalk hgen c hfwd huse hholes

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.connectedComponentIn_eq_of_mem_closure_preconnected
#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_faceChain'
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.keptSupport_subset
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.extend_not_mem_keptSupport
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.cover_deleted
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.noHoles_of_dualChain
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.IsWalkPiece.range_eq
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_graph_dualChain
