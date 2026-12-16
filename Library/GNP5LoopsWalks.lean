import GNP5Loops

/-!
# P5 loops over a planar set: generation by walks, and deformations into the graph

`GNChain.p5LoopsOver_of_tree` needs walks along kept edges generating `π₁(S)`. Here the walks
are *all* closed walks along kept edges (`ClosedWalk`), so generation becomes a statement about
single loops: every loop at the root is homotopic to a closed walk. It splits into

* (a) every loop at the root is homotopic to a loop inside a set `K` (for instance the kept
  graph), which follows from a deformation of `S` into `K` fixing the root
  (`exists_homotopic_subset_of_deformation`); and
* (b) every loop at the root inside `K` is homotopic to a closed walk.

Main results.

* `EmbeddedSmoothGraph.ClosedWalk`, `ClosedWalk.loop`: closed walks along kept edges.
* `exists_homotopic_subset_of_deformation`: a homotopy `H` from the identity, fixing the base
  point, ending in `K`, moves every based loop into `K`.
* `GNChain.p5LoopsOver_of_walkRep`: `P5LoopsOver` from a spanning tree of a graph in `F⁻¹ L` such
  that every loop at the root is homotopic to a closed walk along kept edges.
* `GNChain.p5LoopsOver_of_deformation`: the same from (a) a deformation into `K` and (b) walk
  representatives for loops inside `K`.
-/

noncomputable section
open Set Function Topology TauCeti CategoryTheory FundamentalGroupoid
open scoped Manifold ContDiff unitInterval

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Deformation

variable {X : Type*} [TopologicalSpace X]

/-- **Loops follow a deformation.** If `H : I × X → X` is continuous, `H (0, ·) = id`,
`H (t, o) = o` for all `t` and `H (1, ·)` takes values in `K`, then every loop at `o` is
homotopic to a loop at `o` inside `K` (its image under `H (1, ·)`). -/
theorem exists_homotopic_subset_of_deformation {o : X} {K : Set X} (H : C(I × X, X))
    (h0 : ∀ x, H (0, x) = x) (ho : ∀ t, H (t, o) = o) (h1 : ∀ x, H (1, x) ∈ K)
    (γ : Path o o) : ∃ γ' : Path o o, range γ' ⊆ K ∧ γ.Homotopic γ' := by
  let H1 : C(X, X) := H.comp ⟨fun x => ((1 : I), x), by fun_prop⟩
  have hH1o : H1 o = o := ho 1
  let γ' : Path o o := (γ.map H1.continuous).cast hH1o.symm hH1o.symm
  refine ⟨γ', ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact h1 _
  · refine ⟨{
      toFun := fun st => H (st.1, γ st.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [h0]
      map_one_left := fun t => rfl
      prop' := ?_ }⟩
    intro t x hx
    rcases hx with rfl | hx
    · simp [ho]
    · rw [mem_singleton_iff] at hx
      subst hx
      simp [ho]

end Deformation

namespace EmbeddedSmoothGraph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] (G : EmbeddedSmoothGraph X)

/-- A **closed walk** at the root `r` along edges of `Kp`: vertices `w`, pieces `Q k` running
along `edge k` forwards (`rev k = false`) or backwards. -/
structure ClosedWalk (r : G.V) (Kp : Set G.Ed) where
  n : ℕ
  w : Fin (n + 1) → G.V
  h₀ : w 0 = r
  h₁ : w (Fin.last n) = r
  Q : ∀ k : Fin n, Path (G.pos (w k.castSucc)) (G.pos (w k.succ))
  edge : Fin n → G.Ed
  rev : Fin n → Bool
  hwalk : ∀ k, G.IsWalkPiece (Q k) (edge k) (rev k)
  hKp : ∀ k, edge k ∈ Kp
  hends : ∀ k, (rev k = false → w k.castSucc = G.src (edge k) ∧ w k.succ = G.tgt (edge k)) ∧
    (rev k = true → w k.castSucc = G.tgt (edge k) ∧ w k.succ = G.src (edge k))

variable {G}

/-- The loop at `pos r` of a closed walk. -/
def ClosedWalk.loop {r : G.V} {Kp : Set G.Ed} (W : G.ClosedWalk r Kp) :
    Path (G.pos r) (G.pos r) :=
  (Path.concat (G.pos ∘ W.w) W.Q).cast (congrArg G.pos W.h₀).symm (congrArg G.pos W.h₁).symm

end EmbeddedSmoothGraph

namespace GNChain

open SurfaceDouble SurfaceExtension PeriodTopology EmbeddedSmoothGraph

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- If every loop at `x` is homotopic to a loop of a family, the family generates `π₁`. -/
theorem closure_eq_top_of_forall_homotopic {X : Type*} [TopologicalSpace X] {x : X}
    {ι : Type*} (γ : ι → Path x x) (h : ∀ p : Path x x, ∃ i, p.Homotopic (γ i)) :
    Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => Subgroup.subset_closure ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨i, hi⟩ := h p
  refine ⟨i, ?_⟩
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i)) = g
  rw [← Path.Homotopic.Quotient.eq.mpr hi]
  rw [hp]

/-- **`P5LoopsOver` from walk representatives.** As `p5LoopsOver_of_tree`, with generation
replaced by: every loop at the root is homotopic to a closed walk along kept edges. -/
theorem p5LoopsOver_of_walkRep (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ)
    {L : Set ℂ} (hLc : IsCompact L) (hLi : interior L = ∅) (hLh : NoHoles L)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hKpL : ∀ e ∈ Kp, range (G.arc e) ⊆ F ⁻¹' L) (hrL : F (G.pos r) ∈ L)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
    (htree : ∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e)))
    (hroot : (τ r).Homotopic (Path.refl _))
    (hrep : ∀ γ : Path (G.pos r) (G.pos r), ∃ W : G.ClosedWalk r Kp, γ.Homotopic W.loop) :
    P5LoopsOver d b F := by
  have hgen := closure_eq_top_of_forall_homotopic (fun W : G.ClosedWalk r Kp => W.loop) hrep
  unfold ClosedWalk.loop at hgen
  exact p5LoopsOver_of_tree d b F hLc hLi hLh G r τ hτs Tr Kp hTrKp hKpL hrL hτr hro htree hroot
    (fun W : G.ClosedWalk r Kp => W.n) (fun W => W.w) (fun W => W.h₀) (fun W => W.h₁)
    (fun W => W.Q) (fun W => W.edge) (fun W => W.rev) (fun W => W.hwalk) (fun W => W.hKp)
    (fun W => W.hends) hgen

/-- **`P5LoopsOver` from a deformation into a graph.** As `p5LoopsOver_of_walkRep`, with walk
representatives from (a) a deformation of `S` into a set `K` fixing the root and (b) walk
representatives of loops at the root inside `K`. -/
theorem p5LoopsOver_of_deformation (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ)
    {L : Set ℂ} (hLc : IsCompact L) (hLi : interior L = ∅) (hLh : NoHoles L)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hKpL : ∀ e ∈ Kp, range (G.arc e) ⊆ F ⁻¹' L) (hrL : F (G.pos r) ∈ L)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
    (htree : ∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e)))
    (hroot : (τ r).Homotopic (Path.refl _)) {K : Set (Punctured d b)}
    (H : C(I × Punctured d b, Punctured d b)) (h0 : ∀ x, H (0, x) = x)
    (ho : ∀ t, H (t, G.pos r) = G.pos r) (h1 : ∀ x, H (1, x) ∈ K)
    (hrepK : ∀ γ : Path (G.pos r) (G.pos r), range γ ⊆ K →
      ∃ W : G.ClosedWalk r Kp, γ.Homotopic W.loop) :
    P5LoopsOver d b F := by
  refine p5LoopsOver_of_walkRep d b F hLc hLi hLh G r τ hτs Tr Kp hTrKp hKpL hrL hτr hro htree
    hroot fun γ => ?_
  obtain ⟨γ', hγ'K, hγγ'⟩ := exists_homotopic_subset_of_deformation H h0 ho h1 γ
  obtain ⟨W, hW⟩ := hrepK γ' hγ'K
  exact ⟨W, hγγ'.trans hW⟩

end GNChain

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.exists_homotopic_subset_of_deformation
#print axioms PLaplaceGenus.GNIntegrate.GNChain.closure_eq_top_of_forall_homotopic
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOver_of_walkRep
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOver_of_deformation
