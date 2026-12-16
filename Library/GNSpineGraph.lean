import GNSpinePieces

/-!
# Spines, III: loops along an embedded smooth graph

The output of the spine construction is an **embedded smooth graph**: finitely many smooth
edges, regular on `(0,1)`, whose interior points are met by no other edge and only once by their
own edge on `[0,1]` (`EmbeddedSmoothGraph`). Loops are walks in the graph: every piece runs
along an edge, forwards or backwards (`IsWalkPiece`). If every loop owns a *private edge*
(used by no other piece, run forwards), for instance the cotree edge of a fundamental cycle, the
two private points of `P5LoopTopology` come for free.

* `EmbeddedSmoothGraph.privatePiece`: the private-piece hypotheses of
  `exists_privatePoints_of_privatePieces` from the graph structure.
* `GNChain.p5LoopTopology_of_graph`: generating walks with private edges and a union without
  holes give `P5LoopTopology`.
* `GNChain.p5LoopTopology_of_graph_faceChain`: the same, with `NoHoles` replaced by the
  face-chain condition of `GNSpineFaces` for a larger graph `K` inside the regular core, the
  union of the pieces being what is left after deleting edges of `K`.
-/

noncomputable section
open Set Function Topology TauCeti Relation
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X]

/-- An **embedded smooth graph** in a surface: vertices `pos v`, edges `arc e` from
`pos (src e)` to `pos (tgt e)` with smooth constant extensions, regular on `(0,1)`, and such that
an interior point of an edge is met by no other edge and only once by its own edge on `[0,1]`.
-/
structure EmbeddedSmoothGraph (X : Type*) [TopologicalSpace X] [ChartedSpace EM X] where
  V : Type
  Ed : Type
  pos : V → X
  src : Ed → V
  tgt : Ed → V
  arc : ∀ e, Path (pos (src e)) (pos (tgt e))
  smooth : ∀ e, ContMDiff 𝓘(ℝ) I₂ ∞ (arc e).extend
  regular : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (arc e).extend t ≠ 0
  embedded : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ e', ∀ t ∈ Icc (0 : ℝ) 1,
    (arc e').extend t = (arc e).extend s → e' = e ∧ t = s

namespace EmbeddedSmoothGraph

variable (G : EmbeddedSmoothGraph X)

/-- The parameter on the edge read by a piece run forwards (`false`) or backwards (`true`). -/
def edgeParam (r : Bool) (t : ℝ) : ℝ := if r then 1 - t else t

theorem edgeParam_mem_Icc (r : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    edgeParam r t ∈ Icc (0 : ℝ) 1 := by
  cases r
  · simpa [edgeParam] using ht
  · simp only [edgeParam, ite_true, mem_Icc]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem contDiff_edgeParam (r : Bool) : ContDiff ℝ ∞ (edgeParam r) := by
  cases r
  · have : edgeParam false = id := funext fun t => by simp [edgeParam]
    rw [this]
    exact contDiff_id
  · have : edgeParam true = fun t => 1 - t := funext fun t => by simp [edgeParam]
    rw [this]
    exact contDiff_const.sub contDiff_id

/-- A piece `q` **runs along** the edge `e` in direction `r`. -/
def IsWalkPiece {x y : X} (q : Path x y) (e : G.Ed) (r : Bool) : Prop :=
  ∀ t, q.extend t = (G.arc e).extend (edgeParam r t)

theorem IsWalkPiece.contMDiff {x y : X} {q : Path x y} {e : G.Ed} {r : Bool}
    (h : G.IsWalkPiece q e r) : ContMDiff 𝓘(ℝ) I₂ ∞ q.extend := by
  have : q.extend = (G.arc e).extend ∘ edgeParam r := funext h
  rw [this]
  exact (G.smooth e).comp (contDiff_edgeParam r).contMDiff

/-- **Private pieces from private edges.** Walk pieces `Q i k` along edges `edge i k` in
directions `rev i k`; if the piece `c i` of loop `i` runs forwards along an edge used by no
other piece, then the private-piece hypotheses hold. -/
theorem privatePiece {ι : Type*} {n : ι → ℕ} {z : ∀ i, Fin (n i + 1) → X}
    (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
    (edge : ∀ i, Fin (n i) → G.Ed) (rev : ∀ i, Fin (n i) → Bool)
    (hwalk : ∀ i k, G.IsWalkPiece (Q i k) (edge i k) (rev i k))
    (c : ∀ i, Fin (n i)) (hfwd : ∀ i, rev i (c i) = false)
    (huse : ∀ i j k, edge j k = edge i (c i) → (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩) :
    (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (Q i (c i)).extend t ≠ 0) ∧
    (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j k, ∀ t ∈ Icc (0 : ℝ) 1,
      (Q j k).extend t = (Q i (c i)).extend s →
        (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩ ∧ t = s) := by
  have hc : ∀ i, (Q i (c i)).extend = (G.arc (edge i (c i))).extend := fun i =>
    ContinuousMap.ext fun t => by
      rw [hwalk i (c i) t, hfwd i]
      simp [edgeParam]
  refine ⟨fun i t ht => by rw [hc i]; exact G.regular _ t ht, ?_⟩
  intro i s hs j k t ht he
  rw [hc i, hwalk j k t] at he
  obtain ⟨he', hts⟩ := G.embedded _ s hs _ _ (edgeParam_mem_Icc _ ht) he
  have hσ := huse i j k he'
  refine ⟨hσ, ?_⟩
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.mp hσ
  have hk' : k = c j := eq_of_heq hk
  subst hk'
  rw [hfwd j] at hts
  simpa [edgeParam] using hts

end EmbeddedSmoothGraph

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- **`P5LoopTopology` from walks in an embedded smooth graph.** Generating loops which are
walks in an embedded smooth graph, each owning a private edge run forwards, with a union of
pieces without holes. -/
theorem p5LoopTopology_of_graph (d : Data M) (b : Boundary M)
    (G : EmbeddedSmoothGraph (Punctured d b)) (o : Punctured d b)
    (ι : Type v) [Fintype ι] (n : ι → ℕ) (z : ∀ i, Fin (n i + 1) → Punctured d b)
    (h₀ : ∀ i, z i 0 = o) (h₁ : ∀ i, z i (Fin.last (n i)) = o)
    (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
    (edge : ∀ i, Fin (n i) → G.Ed) (rev : ∀ i, Fin (n i) → Bool)
    (hwalk : ∀ i k, G.IsWalkPiece (Q i k) (edge i k) (rev i k))
    (hgen : Subgroup.closure (range (fun i => FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤)
    (c : ∀ i, Fin (n i)) (hfwd : ∀ i, rev i (c i) = false)
    (huse : ∀ i j k, edge j k = edge i (c i) → (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩)
    (hholes : NoHoles (⋃ i, ⋃ k, range (Q i k))) : P5LoopTopology d b := by
  obtain ⟨hreg, hpriv⟩ := G.privatePiece Q edge rev hwalk c hfwd huse
  exact p5LoopTopology_of_privatePieces d b o ι n z h₀ h₁ Q (fun i k => (hwalk i k).contMDiff)
    hgen c hreg hpriv hholes

variable [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **`P5LoopTopology` from walks and a face chain.** There is a regular compact core such that
generating walks in an embedded smooth graph with private edges give `P5LoopTopology` as soon
as the union `K'` of their pieces is obtained from a closed `K ⊆ core` by deleting points through
which the faces of `K` chain to the end. -/
theorem p5LoopTopology_of_graph_faceChain (d : Data M) (b : Boundary M) :
    ∃ D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)},
      IsCompact D.core ∧ ConnectedSpace D.core ∧ range (front d) ⊆ D.core ∧
      ∀ (G : EmbeddedSmoothGraph (Punctured d b)) (o : Punctured d b)
        (ι : Type v) [Fintype ι] (n : ι → ℕ) (z : ∀ i, Fin (n i + 1) → Punctured d b)
        (h₀ : ∀ i, z i 0 = o) (h₁ : ∀ i, z i (Fin.last (n i)) = o)
        (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
        (edge : ∀ i, Fin (n i) → G.Ed) (rev : ∀ i, Fin (n i) → Bool),
        (∀ i k, G.IsWalkPiece (Q i k) (edge i k) (rev i k)) →
        Subgroup.closure (range (fun i => FundamentalGroup.fromPath
          ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤ →
        ∀ (c : ∀ i, Fin (n i)), (∀ i, rev i (c i) = false) →
        (∀ i j k, edge j k = edge i (c i) → (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩) →
        ∀ K : Set (Punctured d b), (⋃ i, ⋃ k, range (Q i k)) ⊆ K → K ⊆ range D.includeCore →
        (∀ p ∈ K, p ∉ (⋃ i, ⋃ k, range (Q i k)) →
          ∃ x ∉ K, p ∈ closure (connectedComponentIn Kᶜ x)) →
        (∀ x ∉ K, ∃ y, y ∉ range D.includeCore ∧
          ReflTransGen (FaceAdj K (⋃ i, ⋃ k, range (Q i k))) x y) →
        P5LoopTopology d b := by
  obtain ⟨D, hcpt, hconn, hfront, hD⟩ := noHoles_of_faceChain_puncturedEnd d b
  refine ⟨D, hcpt, hconn, hfront, ?_⟩
  intro G o ι _ n z h₀ h₁ Q edge rev hwalk hgen c hfwd huse K hK'K hKD hcover hchain
  exact p5LoopTopology_of_graph d b G o ι n z h₀ h₁ Q edge rev hwalk hgen c hfwd huse
    (hD K _ hK'K hKD hcover hchain)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.edgeParam_mem_Icc
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.contDiff_edgeParam
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.IsWalkPiece.contMDiff
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.privatePiece
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_graph
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_graph_faceChain
