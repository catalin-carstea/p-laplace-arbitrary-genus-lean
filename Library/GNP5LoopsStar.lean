import GNP5LoopsGraph
import GNP5RungeStar

/-!
# Loops over a planar star from a graph and a deformation

Star versions of `GNChain.p5LoopsOver_of_graph_loops` and
`GNChain.p5LoopsOver_of_graph_deformation` (`GNP5LoopsGraph`): the conclusion keeps the planar
star, `P5LoopsOverStar d b F`, as needed by `GNChain.p5_of_doubleJ_loopsOverStar`.

* `GNChain.p5LoopsOverStar_of_graph_loops`, `GNChain.p5LoopsOverStar_of_graph_deformation`.
* `GNChain.StarGraphDeformation d b F`: the remaining topological premise, stated for one `F`:
  a finite `s ⊆ ℂ`, a centre `c₀`, an embedded smooth graph with finitely many vertices and edges,
  injective vertex positions, all edges over the star `⋃ c ∈ s, [c₀, c]`, connected from a root
  `r` which is not an interior point of an edge, and a homotopy of the identity of `S` fixing
  `pos r` into the support of the graph.
* `GNChain.StarGraphLoops d b F`: the same with the deformation replaced by "every loop at
  `pos r` is homotopic to a loop in the support of the graph" (implied by the deformation form,
  `GNChain.starGraphLoops_of_starGraphDeformation`); `GNChain.p5_of_doubleJ_starGraphLoops`.
* `GNChain.p5LoopsOverStar_of_starGraphDeformation` and
  `GNChain.p5_of_doubleJ_starGraphDeformation`: P5 on the compact double from that premise for
  every holomorphic, open, proper `F` with finite fibres.
-/

noncomputable section
open Set Function Topology TauCeti CategoryTheory FundamentalGroupoid Relation
open scoped Manifold ContDiff unitInterval

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology EmbeddedSmoothGraph
open ComplexAtlas GNNonvanishing GNHolForm

section Over

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- **`P5LoopsOverStar` from a connected graph over a planar star carrying all loops.** -/
theorem p5LoopsOverStar_of_graph_loops (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ)
    (s : Finset ℂ) (c₀ : ℂ)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.V] [Finite G.Ed]
    (hpos : Injective G.pos) (hL : ∀ e, range (G.arc e) ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c) (r : G.V)
    (hconn : ∀ v, ReflTransGen (G.KeptAdj univ) r v)
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
    (hrK : G.pos r ∈ G.support)
    (hmove : ∀ γ : Path (G.pos r) (G.pos r), ∃ γ' : Path (G.pos r) (G.pos r),
      range γ' ⊆ G.support ∧ γ.Homotopic γ') :
    P5LoopsOverStar d b F := by
  obtain ⟨τ, Tr, -, hτs, hτr, htree, hroot⟩ := G.exists_spanningTree univ r hconn
  -- all fundamental cycles generate
  have hall : G.cycleGroup τ = ⊤ := by
    refine eq_top_iff.mpr fun g _ => ?_
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    obtain ⟨p', hp'K, hpp'⟩ := hmove p
    have hmem := fromPath_mem_cycleGroup G τ hpos hroot hro p' hp'K
    have hg : g = FundamentalGroup.fromPath ⟦p'⟧ := by
      change g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')
      rw [← Path.Homotopic.Quotient.eq.mpr hpp', hp]
    rw [hg]
    exact hmem
  -- hence so do the cotree cycles
  have hcyc : Subgroup.closure (range (fun e : {e // e ∈ (univ : Set G.Ed) ∧ e ∉ Tr} =>
      FundamentalGroup.fromPath ⟦G.cycleLoop τ e.1⟧)) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hall]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨e, rfl⟩
    show FundamentalGroup.fromPath ⟦G.cycleLoop τ e⟧ ∈ _
    by_cases he : e ∈ Tr
    · rw [cycleLoop_tree G τ (htree e he)]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨⟨e, mem_univ e, he⟩, rfl⟩
  obtain ⟨ιc, hι, nc, z, hz₀, hz₁, Qc, hsmooth, hgenc, κ, τ', hτ', hr', honce, hinj, hsub⟩ :=
    exists_treeLoops_of_cycles d b G r τ hτs Tr univ (subset_univ _) hτr hro hcyc
  have hKL : G.keptSupport univ ∪ {G.pos r} ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c := by
    refine union_subset (iUnion₂_subset fun e _ => hL e) (singleton_subset_iff.mpr ?_)
    obtain ⟨_, ⟨e, rfl⟩, hre⟩ := hrK
    exact hL e hre
  exact ⟨s, c₀, G.pos r, ιc, hι, nc, z, hz₀, hz₁, Qc, hsmooth, hgenc, κ, τ', hτ', hr',
    honce, hinj, fun i k => (hsub i k).trans hKL⟩

/-- **`P5LoopsOverStar` from a connected graph over a planar star and a deformation onto it.** -/
theorem p5LoopsOverStar_of_graph_deformation (d : Data M) (b : Boundary M)
    (F : Punctured d b → ℂ) (s : Finset ℂ) (c₀ : ℂ)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.V] [Finite G.Ed]
    (hpos : Injective G.pos) (hL : ∀ e, range (G.arc e) ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c)
    (r : G.V) (hconn : ∀ v, ReflTransGen (G.KeptAdj univ) r v)
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
    (H : C(I × Punctured d b, Punctured d b)) (h0 : ∀ x, H (0, x) = x)
    (ho : ∀ t, H (t, G.pos r) = G.pos r) (h1 : ∀ x, H (1, x) ∈ G.support) :
    P5LoopsOverStar d b F := by
  have hrK : G.pos r ∈ G.support := by
    have := h1 (G.pos r)
    rwa [ho] at this
  exact p5LoopsOverStar_of_graph_loops d b F s c₀ G hpos hL r hconn hro hrK
    (exists_homotopic_subset_of_deformation H h0 ho h1)

/-- **The remaining topological premise for one `F`.** A planar star `⋃ c ∈ s, [c₀, c]`, an
embedded smooth graph in `S` with finitely many vertices and edges, injective vertex positions
and all edges over the star, in which every vertex is joined by edges to a root `r` that is not
an interior point of an edge, and a homotopy of the identity of `S`, fixing `pos r`, ending
inside the support of the graph. -/
def StarGraphDeformation (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) : Prop :=
  ∃ (s : Finset ℂ) (c₀ : ℂ) (G : EmbeddedSmoothGraph (Punctured d b)) (_ : Finite G.V)
    (_ : Finite G.Ed), Injective G.pos ∧
    (∀ e, range (G.arc e) ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c) ∧
    ∃ r : G.V, (∀ v, ReflTransGen (G.KeptAdj univ) r v) ∧
      (∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, (G.arc e).extend t ≠ G.pos r) ∧
      ∃ H : C(I × Punctured d b, Punctured d b), (∀ x, H (0, x) = x) ∧
        (∀ t, H (t, G.pos r) = G.pos r) ∧ ∀ x, H (1, x) ∈ G.support

/-- **`P5LoopsOverStar` from the graph-and-deformation premise.** -/
theorem p5LoopsOverStar_of_starGraphDeformation (d : Data M) (b : Boundary M)
    (F : Punctured d b → ℂ) (h : StarGraphDeformation d b F) : P5LoopsOverStar d b F := by
  obtain ⟨s, c₀, G, hV, hE, hpos, hL, r, hconn, hro, H, h0, ho, h1⟩ := h
  exact p5LoopsOverStar_of_graph_deformation d b F s c₀ G hpos hL r hconn hro H h0 ho h1

/-- **The remaining topological premise for one `F`, loop-wise form.** As
`StarGraphDeformation`, with the deformation replaced by: every loop at `pos r` is homotopic to a
loop inside the support of the graph, and `pos r` lies on the graph. -/
def StarGraphLoops (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) : Prop :=
  ∃ (s : Finset ℂ) (c₀ : ℂ) (G : EmbeddedSmoothGraph (Punctured d b)) (_ : Finite G.V)
    (_ : Finite G.Ed), Injective G.pos ∧
    (∀ e, range (G.arc e) ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c) ∧
    ∃ r : G.V, (∀ v, ReflTransGen (G.KeptAdj univ) r v) ∧
      (∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, (G.arc e).extend t ≠ G.pos r) ∧ G.pos r ∈ G.support ∧
      ∀ γ : Path (G.pos r) (G.pos r), ∃ γ' : Path (G.pos r) (G.pos r),
        range γ' ⊆ G.support ∧ γ.Homotopic γ'

/-- The deformation premise implies the loop-wise premise. -/
theorem starGraphLoops_of_starGraphDeformation (d : Data M) (b : Boundary M)
    (F : Punctured d b → ℂ) (h : StarGraphDeformation d b F) : StarGraphLoops d b F := by
  obtain ⟨s, c₀, G, hV, hE, hpos, hL, r, hconn, hro, H, h0, ho, h1⟩ := h
  refine ⟨s, c₀, G, hV, hE, hpos, hL, r, hconn, hro, ?_,
    exists_homotopic_subset_of_deformation H h0 ho h1⟩
  have := h1 (G.pos r)
  rwa [ho] at this

/-- **`P5LoopsOverStar` from the loop-wise graph premise.** -/
theorem p5LoopsOverStar_of_starGraphLoops (d : Data M) (b : Boundary M)
    (F : Punctured d b → ℂ) (h : StarGraphLoops d b F) : P5LoopsOverStar d b F := by
  obtain ⟨s, c₀, G, hV, hE, hpos, hL, r, hconn, hro, hrK, hmove⟩ := h
  exact p5LoopsOverStar_of_graph_loops d b F s c₀ G hpos hL r hconn hro hrK hmove

end Over

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **P5 on the compact double from the loop-wise graph premise** for every holomorphic, open,
proper `F : S → ℂ` with finite fibres. -/
theorem p5_of_doubleJ_starGraphLoops (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      StarGraphLoops d b F) :
    P5 d b J :=
  p5_of_doubleJ_loopsOverStar d b J hJ fun F hF hFo hFp hfin =>
    p5LoopsOverStar_of_starGraphLoops d b F (hT F hF hFo hFp hfin)

/-- **P5 on the compact double from the graph-and-deformation premise** for every holomorphic,
open, proper `F : S → ℂ` with finite fibres. -/
theorem p5_of_doubleJ_starGraphDeformation (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      StarGraphDeformation d b F) :
    P5 d b J :=
  p5_of_doubleJ_loopsOverStar d b J hJ fun F hF hFo hFp hfin =>
    p5LoopsOverStar_of_starGraphDeformation d b F (hT F hF hFo hFp hfin)

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverStar_of_graph_loops
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverStar_of_graph_deformation
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverStar_of_starGraphDeformation
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_starGraphDeformation
#print axioms PLaplaceGenus.GNIntegrate.GNChain.starGraphLoops_of_starGraphDeformation
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverStar_of_starGraphLoops
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_starGraphLoops
