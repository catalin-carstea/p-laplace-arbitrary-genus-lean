import GNSpineCycles

/-!
# Spines, XI: the loop topology of P5 from a spanning tree

The fundamental cycles `τ (src e) ⬝ e ⬝ (τ (tgt e))⁻¹` of the kept cotree edges, written as
loops of three smooth pieces, carry all the data of `GNChain.P5LoopTopology`: they generate
`π₁` when walks along the kept edges do (`closure_cycleLoops_eq_top`), their middle pieces are
private when the tree paths run inside the tree edges, and their union lies in the kept graph,
so it has no holes as soon as the kept graph has none.

* `EmbeddedSmoothGraph.interior_support_eq_empty`: a graph with finitely many edges has empty
  interior.
* `GNChain.p5LoopTopology_of_tree`: **P5 loop topology from a tree.**
* `GNChain.p5LoopTopology_of_tree_dualChain`: the same with `NoHoles` of the kept graph replaced
  by the dual face chain of `GNSpineDual`, inside the regular core: the form of the remaining
  premise.
-/

noncomputable section
open Set Function Topology TauCeti Relation CategoryTheory FundamentalGroupoid
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

namespace EmbeddedSmoothGraph

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  (G : EmbeddedSmoothGraph X)

/-- The support of a graph with finitely many edges has empty interior. -/
theorem interior_support_eq_empty [Finite G.Ed] : interior G.support = ∅ := by
  have hnd : IsNowhereDense G.support :=
    IsNowhereDense.iUnion fun e =>
      ((isCompact_range (G.arc e).continuous).isClosed.isNowhereDense_iff).mpr (by
        have h := interior_range_path_eq_empty (G.arc e) (G.smooth e)
        exact h)
  refine subset_empty_iff.mp ?_
  rw [← hnd]
  exact interior_mono subset_closure

omit [IsManifold I₂ ∞ X] in
theorem isClosed_keptSupport [Finite G.Ed] (S : Set G.Ed) : IsClosed (G.keptSupport S) := by
  have : G.keptSupport S = ⋃ e : S, range (G.arc e.1) := by
    simp only [keptSupport, iUnion_subtype]
  rw [this]
  exact (isCompact_iUnion fun e : S => isCompact_range (G.arc e.1).continuous).isClosed

end EmbeddedSmoothGraph

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology EmbeddedSmoothGraph

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- The three pieces of the fundamental cycle of an edge. -/
def cyclePieces {X : Type*} [TopologicalSpace X] [ChartedSpace EM X]
    (G : EmbeddedSmoothGraph X) {r : G.V} (τ : ∀ v, Path (G.pos r) (G.pos v)) (e : G.Ed) :
    ∀ k : Fin 3, Path ((![G.pos r, G.pos (G.src e), G.pos (G.tgt e), G.pos r] : Fin 4 → X)
      k.castSucc) ((![G.pos r, G.pos (G.src e), G.pos (G.tgt e), G.pos r] : Fin 4 → X) k.succ)
  | 0 => τ (G.src e)
  | 1 => G.arc e
  | 2 => (τ (G.tgt e)).symm

/-- **P5 loop topology from a spanning tree.** Let `G` be an embedded smooth graph with finitely
many edges in the punctured double, with a kept edge set `Kp ⊇ Tr`, a root `r` and smooth tree
paths `τ v` running inside the tree edges (or staying at the root), such that every tree edge
satisfies `τ (src e) ⬝ e ≃ τ (tgt e)`. If walks along kept edges generate `π₁` at `pos r`, and the
kept graph (which contains `pos r`) has no holes, then `P5LoopTopology d b` holds, the loops
being the fundamental cycles of the kept cotree edges. -/
theorem p5LoopTopology_of_tree (d : Data M) (b : Boundary M)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
    (hrK : G.pos r ∈ G.keptSupport Kp)
    (htree : ∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e)))
    (hroot : (τ r).Homotopic (Path.refl _))
    {ι : Type*} (n : ι → ℕ) (w : ∀ i, Fin (n i + 1) → G.V) (h₀ : ∀ i, w i 0 = r)
    (h₁ : ∀ i, w i (Fin.last (n i)) = r)
    (Q : ∀ i (k : Fin (n i)), Path (G.pos (w i k.castSucc)) (G.pos (w i k.succ)))
    (edge : ∀ i, Fin (n i) → G.Ed) (rev : ∀ i, Fin (n i) → Bool)
    (hwalk : ∀ i k, G.IsWalkPiece (Q i k) (edge i k) (rev i k))
    (hKp : ∀ i k, edge i k ∈ Kp)
    (hends : ∀ i k, (rev i k = false → w i k.castSucc = G.src (edge i k) ∧
        w i k.succ = G.tgt (edge i k)) ∧
      (rev i k = true → w i k.castSucc = G.tgt (edge i k) ∧ w i k.succ = G.src (edge i k)))
    (hgen : Subgroup.closure (range (fun i => FundamentalGroup.fromPath
      ⟦(Path.concat (G.pos ∘ w i) (Q i)).cast (congrArg G.pos (h₀ i)).symm
        (congrArg G.pos (h₁ i)).symm⟧)) = ⊤)
    (hholes : NoHoles (G.keptSupport Kp)) : P5LoopTopology d b := by
  classical
  let C := {e : G.Ed // e ∈ Kp ∧ e ∉ Tr}
  let ιc := ULift.{v} C
  have : Finite ιc := Finite.of_equiv C Equiv.ulift.symm
  let : Fintype ιc := Fintype.ofFinite ιc
  let o := G.pos r
  let z : ιc → Fin (3 + 1) → Punctured d b := fun i =>
    ![o, G.pos (G.src i.down.1), G.pos (G.tgt i.down.1), o]
  let Qc : ∀ i : ιc, ∀ k : Fin 3, Path (z i k.castSucc) (z i k.succ) := fun i =>
    cyclePieces G τ i.down.1
  have hQ0 : ∀ i : ιc, Qc i 0 = τ (G.src i.down.1) := fun _ => rfl
  have hQ1 : ∀ i : ιc, Qc i 1 = G.arc i.down.1 := fun _ => rfl
  have hQ2 : ∀ i : ιc, Qc i 2 = (τ (G.tgt i.down.1)).symm := fun _ => rfl
  -- smoothness of the pieces
  have hsmooth : ∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Qc i k).extend := by
    intro i k
    fin_cases k
    · exact hτs _
    · exact G.smooth _
    · exact contMDiff_symm_extend _ (hτs _)
  -- the cycles generate
  have hcls : ∀ i : ιc, FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Qc i)).cast (rfl : z i 0 = o).symm
        (rfl : z i (Fin.last 3) = o).symm⟧ =
      FundamentalGroup.fromPath ⟦G.cycleLoop τ i.down.1⟧ := by
    intro i
    change End.of (pathCls _) = End.of (pathCls _)
    congr 1
    rw [pathCls_cycleLoop]
    change pathCls (Path.concat (z i) (Qc i)) = _
    rw [Path.concat_succ, pathCls_trans, Path.concat_succ, pathCls_trans, Path.concat_succ,
      pathCls_trans, Path.concat_zero]
    simp only [Category.assoc]
    change 𝟙 _ ≫ pathCls (τ (G.src i.down.1)) ≫ pathCls (G.arc i.down.1) ≫
      pathCls (τ (G.tgt i.down.1)).symm = _
    rw [pathCls_symm, Category.id_comp]
  have hgenc : Subgroup.closure (range (fun i : ιc => FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Qc i)).cast (rfl : z i 0 = o).symm
        (rfl : z i (Fin.last 3) = o).symm⟧)) = ⊤ := by
    have h := G.closure_cycleLoops_eq_top τ Tr Kp htree hroot n w h₀ h₁ Q edge rev hwalk hKp
      hends hgen
    rw [← h]
    congr 1
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.down, (hcls i).symm⟩
    · rintro ⟨e, rfl⟩
      exact ⟨ULift.up e, hcls _⟩
  -- privacy of the middle pieces
  have hτK : ∀ v, ∀ t, (τ v).extend t ∈ G.keptSupport Tr ∪ {o} := fun v t =>
    hτr v (by rw [← Path.extend_range]; exact mem_range_self t)
  have hint : ∀ (i : ιc) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
      (G.arc i.down.1).extend s ∉ G.keptSupport Tr ∪ {o} := by
    intro i s hs hmem
    rcases hmem with hT | ho
    · exact G.extend_not_mem_keptSupport i.down.2.2 hs hT
    · exact hro _ s hs ho
  have hpriv : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j k, ∀ t ∈ Icc (0 : ℝ) 1,
      (Qc j k).extend t = (Qc i 1).extend s →
        (⟨j, k⟩ : Σ _ : ιc, Fin 3) = ⟨i, 1⟩ ∧ t = s := by
    intro i s hs j k t ht he
    rw [hQ1] at he
    fin_cases k
    · exfalso
      have h := hτK (G.src j.down.1) t
      rw [show (τ (G.src j.down.1)).extend t = (G.arc i.down.1).extend s from he] at h
      exact hint i s hs h
    · change (G.arc j.down.1).extend t = _ at he
      obtain ⟨hje, rfl⟩ := G.embedded _ s hs _ t ht he
      have hji : j = i := by
        cases i; cases j
        congr 1
        exact Subtype.ext hje
      subst hji
      exact ⟨rfl, rfl⟩
    · exfalso
      have h := hτK (G.tgt j.down.1) (1 - t)
      rw [← Path.extend_symm_apply,
        show ((τ (G.tgt j.down.1)).symm).extend t = (G.arc i.down.1).extend s from he] at h
      exact hint i s hs h
  have hreg : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (Qc i 1).extend t ≠ 0 :=
    fun i t ht => G.regular _ t ht
  -- no holes
  have hsub : (⋃ i, ⋃ k, range (Qc i k)) ⊆ G.keptSupport Kp := by
    have hTK : G.keptSupport Tr ∪ {o} ⊆ G.keptSupport Kp :=
      union_subset (iUnion₂_subset fun e he =>
        subset_iUnion₂_of_subset e (hTrKp he) subset_rfl) (singleton_subset_iff.mpr hrK)
    refine iUnion_subset fun i => iUnion_subset fun k => ?_
    fin_cases k
    · exact (hτr _).trans hTK
    · exact subset_iUnion₂_of_subset i.down.1 i.down.2.1 subset_rfl
    · change range (τ (G.tgt i.down.1)).symm ⊆ _
      rw [Path.symm_range]
      exact (hτr _).trans hTK
  have hclosed : IsClosed (⋃ i, ⋃ k, range (Qc i k)) :=
    (isCompact_iUnion_range_pieces Qc).isClosed
  have hint0 : interior (G.keptSupport Kp) = ∅ :=
    subset_empty_iff.mp ((interior_mono (G.keptSupport_subset Kp)).trans
      G.interior_support_eq_empty.subset)
  have : LocallyConnectedSpace (Punctured d b) := ChartedSpace.locallyConnectedSpace EM _
  have hholes' := noHoles_of_subset_of_interior_eq_empty hclosed hsub hint0 hholes
  exact p5LoopTopology_of_privatePieces d b o ιc (fun _ => 3) z (fun _ => rfl) (fun _ => rfl) Qc
    hsmooth hgenc (fun _ => 1) hreg hpriv hholes'

variable [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **The remaining premise, in graph form.** There is a regular compact core `D.core` of the
punctured double such that `P5LoopTopology d b` follows from: an embedded smooth graph `G` with
finitely many edges inside the core; a set `Kp` of kept edges containing a set `Tr` of tree edges,
a root `r` on the kept graph and smooth tree paths inside the tree edges with
`τ (src e) ⬝ e ≃ τ (tgt e)` on tree edges; walks along kept edges generating `π₁` at `pos r`;
and a chain, from every face of `G` to the end, of faces adjacent across deleted edges. -/
theorem p5LoopTopology_of_tree_dualChain (d : Data M) (b : Boundary M) :
    ∃ D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)},
      IsCompact D.core ∧ ConnectedSpace D.core ∧ range (front d) ⊆ D.core ∧
      ∀ (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed], G.support ⊆ range D.includeCore →
      ∀ (r : G.V) (τ : ∀ v, Path (G.pos r) (G.pos v)),
        (∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend) →
      ∀ (Tr Kp : Set G.Ed), Tr ⊆ Kp →
        (∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r}) →
        (∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r) →
        G.pos r ∈ G.keptSupport Kp →
        (∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e))) →
        (τ r).Homotopic (Path.refl _) →
      ∀ {ι : Type} (n : ι → ℕ) (w : ∀ i, Fin (n i + 1) → G.V) (h₀ : ∀ i, w i 0 = r)
        (h₁ : ∀ i, w i (Fin.last (n i)) = r)
        (Q : ∀ i (k : Fin (n i)), Path (G.pos (w i k.castSucc)) (G.pos (w i k.succ)))
        (edge : ∀ i, Fin (n i) → G.Ed) (rev : ∀ i, Fin (n i) → Bool),
        (∀ i k, G.IsWalkPiece (Q i k) (edge i k) (rev i k)) →
        (∀ i k, edge i k ∈ Kp) →
        (∀ i k, (rev i k = false → w i k.castSucc = G.src (edge i k) ∧
            w i k.succ = G.tgt (edge i k)) ∧
          (rev i k = true → w i k.castSucc = G.tgt (edge i k) ∧
            w i k.succ = G.src (edge i k))) →
        Subgroup.closure (range (fun i => FundamentalGroup.fromPath
          ⟦(Path.concat (G.pos ∘ w i) (Q i)).cast (congrArg G.pos (h₀ i)).symm
            (congrArg G.pos (h₁ i)).symm⟧)) = ⊤ →
        (∀ x ∉ G.support, ∃ y, y ∉ range D.includeCore ∧
          ReflTransGen (FaceAdj G.support (G.keptSupport Kp)) x y) →
        P5LoopTopology d b := by
  obtain ⟨D, -, hcpt, hconn, hfront, -, -, -, -, -, -, hEconn, hEc⟩ :=
    exists_regularCompactCore_of_puncturedDouble d b
  refine ⟨D, hcpt, hconn, hfront, ?_⟩
  intro G _ hGD r τ hτs Tr Kp hTrKp hτr hro hrK htree hroot ι n w h₀ h₁ Q edge rev hwalk hKp
    hends hgen hchain
  have hholes : NoHoles (G.keptSupport Kp) :=
    G.noHoles_of_dualChain Kp hEconn.isPreconnected (compl_subset_compl.mpr hGD) hEc
      fun x hx => (hchain x hx).imp fun _ hy => ⟨hy.1, hy.2⟩
  exact p5LoopTopology_of_tree d b G r τ hτs Tr Kp hTrKp hτr hro hrK htree hroot n w h₀ h₁ Q
    edge rev hwalk hKp hends hgen hholes

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.interior_support_eq_empty
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.isClosed_keptSupport
#print axioms PLaplaceGenus.GNIntegrate.GNChain.cyclePieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_tree
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_tree_dualChain
