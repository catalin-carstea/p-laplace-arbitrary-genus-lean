import GNP5LoopsWalks

/-!
# Spanning trees of embedded smooth graphs

The tree data of `GNChain.p5LoopsOver_of_tree` (a set `Tr` of tree edges and smooth tree paths
`τ v` from the root inside the tree edges, with `τ (src e) ⬝ e ≃ τ (tgt e)` for tree edges) exist
for every embedded smooth graph with finitely many vertices in which every vertex is joined to
the root by kept edges (`EmbeddedSmoothGraph.exists_spanningTree`). The tree is grown one edge
at a time; each new tree path is the old tree path followed by the new edge, forwards or
backwards, and stays a single smooth piece (`contMDiff_trans_extend`).
-/

noncomputable section
open Set Function Topology TauCeti CategoryTheory FundamentalGroupoid Relation
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

namespace EmbeddedSmoothGraph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  (G : EmbeddedSmoothGraph X)

open scoped Classical

/-- Two vertices joined by an edge of `Kp`, in either direction. -/
def KeptAdj (Kp : Set G.Ed) (x y : G.V) : Prop :=
  ∃ e ∈ Kp, (G.src e = x ∧ G.tgt e = y) ∨ (G.tgt e = x ∧ G.src e = y)

/-- The tree invariant on a set `A` of reached vertices. -/
def TreeOn (Kp : Set G.Ed) (r : G.V) (A : Finset G.V) : Prop :=
  ∃ (τ : ∀ v, Path (G.pos r) (G.pos v)) (Tr : Set G.Ed), Tr ⊆ Kp ∧
    (∀ e ∈ Tr, G.src e ∈ A ∧ G.tgt e ∈ A) ∧
    (∀ v ∈ A, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend) ∧
    (∀ v ∈ A, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r}) ∧
    (∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e))) ∧
    (τ r).Homotopic (Path.refl _)

omit [IsManifold I₂ ∞ X] in
theorem keptSupport_mono {S T : Set G.Ed} (h : S ⊆ T) : G.keptSupport S ⊆ G.keptSupport T :=
  iUnion₂_subset fun e he _ hx => mem_iUnion₂.mpr ⟨e, h he, hx⟩

omit [IsManifold I₂ ∞ X] in
theorem range_arc_subset_keptSupport {S : Set G.Ed} {e : G.Ed} (he : e ∈ S) :
    range (G.arc e) ⊆ G.keptSupport S := fun _ hx => mem_iUnion₂.mpr ⟨e, he, hx⟩

/-- Replace the tree path at `u` by `p`. -/
def updatePath {r : G.V} (τ : ∀ v, Path (G.pos r) (G.pos v)) (u : G.V)
    (p : Path (G.pos r) (G.pos u)) : ∀ v, Path (G.pos r) (G.pos v) := fun v =>
  if h : v = u then p.cast rfl (congrArg G.pos h) else τ v

omit [IsManifold I₂ ∞ X] in
theorem updatePath_self {r : G.V} (τ : ∀ v, Path (G.pos r) (G.pos v)) (u : G.V)
    (p : Path (G.pos r) (G.pos u)) : G.updatePath τ u p u = p := by
  simp [updatePath]

omit [IsManifold I₂ ∞ X] in
theorem updatePath_ne {r : G.V} (τ : ∀ v, Path (G.pos r) (G.pos v)) (u : G.V)
    (p : Path (G.pos r) (G.pos u)) {v : G.V} (hv : v ≠ u) : G.updatePath τ u p v = τ v := by
  simp [updatePath, hv]

omit [IsManifold I₂ ∞ X] in
/-- One growth step of the tree, given the new tree path. -/
theorem treeOn_insert_aux (Kp : Set G.Ed) (r : G.V) (A : Finset G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (Tr : Set G.Ed) (hTrK : Tr ⊆ Kp)
    (hTrA : ∀ e ∈ Tr, G.src e ∈ A ∧ G.tgt e ∈ A)
    (hsm : ∀ v ∈ A, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (hrange : ∀ v ∈ A, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (htree : ∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e)))
    (hroot : (τ r).Homotopic (Path.refl _))
    (hrA : r ∈ A) (e : G.Ed) (he : e ∈ Kp) (u : G.V) (hu : u ∉ A)
    (hsrc : G.src e ∈ insert u A) (htgt : G.tgt e ∈ insert u A)
    (p : Path (G.pos r) (G.pos u)) (hpsm : ContMDiff 𝓘(ℝ) I₂ ∞ p.extend)
    (hprange : range p ⊆ G.keptSupport (insert e Tr) ∪ {G.pos r})
    (hnew : (((G.updatePath τ u p) (G.src e)).trans (G.arc e)).Homotopic
      ((G.updatePath τ u p) (G.tgt e))) :
    G.TreeOn Kp r (insert u A) := by
  classical
  have hτ'A : ∀ v ∈ A, G.updatePath τ u p v = τ v := fun v hv =>
    G.updatePath_ne τ u p (fun h => hu (h ▸ hv))
  refine ⟨G.updatePath τ u p, insert e Tr, insert_subset he hTrK, ?_, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    rcases he' with rfl | he'
    · exact ⟨hsrc, htgt⟩
    · exact ⟨Finset.mem_insert_of_mem (hTrA e' he').1, Finset.mem_insert_of_mem (hTrA e' he').2⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [G.updatePath_self]; exact hpsm
    · rw [hτ'A v hv]; exact hsm v hv
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [G.updatePath_self]; exact hprange
    · rw [hτ'A v hv]
      exact (hrange v hv).trans
        (union_subset_union_left _ (G.keptSupport_mono (subset_insert e Tr)))
  · intro e' he'
    rcases he' with rfl | he'
    · exact hnew
    · rw [hτ'A _ (hTrA e' he').1, hτ'A _ (hTrA e' he').2]
      exact htree e' he'
  · rw [hτ'A r hrA]; exact hroot

/-- One growth step of the tree: a new vertex `u` joined to a reached vertex by a kept edge. -/
theorem treeOn_insert (Kp : Set G.Ed) (r : G.V) (A : Finset G.V) (hA : G.TreeOn Kp r A)
    (hrA : r ∈ A) (e : G.Ed) (he : e ∈ Kp) (u : G.V) (hu : u ∉ A)
    (hcross : (G.src e ∈ A ∧ G.tgt e = u) ∨ (G.tgt e ∈ A ∧ G.src e = u)) :
    G.TreeOn Kp r (insert u A) := by
  classical
  obtain ⟨τ, Tr, hTrK, hTrA, hsm, hrange, htree, hroot⟩ := hA
  have hTr : G.keptSupport Tr ∪ {G.pos r} ⊆ G.keptSupport (insert e Tr) ∪ {G.pos r} :=
    union_subset_union_left _ (G.keptSupport_mono (subset_insert e Tr))
  have harc : range (G.arc e) ⊆ G.keptSupport (insert e Tr) ∪ {G.pos r} :=
    (G.range_arc_subset_keptSupport (mem_insert e Tr)).trans subset_union_left
  rcases hcross with ⟨hsA, rfl⟩ | ⟨htA, rfl⟩
  · have hne : G.src e ≠ G.tgt e := fun h => hu (h ▸ hsA)
    refine G.treeOn_insert_aux Kp r A τ Tr hTrK hTrA hsm hrange htree hroot hrA e he _ hu
      (Finset.mem_insert_of_mem hsA) (Finset.mem_insert_self _ _)
      ((τ (G.src e)).trans (G.arc e)) (contMDiff_trans_extend _ _ (hsm _ hsA) (G.smooth e)) ?_ ?_
    · rw [Path.trans_range]
      exact union_subset ((hrange _ hsA).trans hTr) harc
    · rw [G.updatePath_self, G.updatePath_ne _ _ _ hne]
  · have hne : G.tgt e ≠ G.src e := fun h => hu (h ▸ htA)
    refine G.treeOn_insert_aux Kp r A τ Tr hTrK hTrA hsm hrange htree hroot hrA e he _ hu
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem htA)
      ((τ (G.tgt e)).trans (G.arc e).symm)
      (contMDiff_trans_extend _ _ (hsm _ htA) (contMDiff_symm_extend _ (G.smooth e))) ?_ ?_
    · rw [Path.trans_range, Path.symm_range]
      exact union_subset ((hrange _ htA).trans hTr) harc
    · rw [G.updatePath_self, G.updatePath_ne _ _ _ hne]
      refine Path.Homotopic.Quotient.eq.mp ?_
      change pathCls _ = pathCls _
      rw [pathCls_trans, pathCls_trans, pathCls_symm, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]

omit [IsManifold I₂ ∞ X] in
/-- If `A` misses a vertex joined to `r ∈ A` by kept edges, some kept edge leaves `A`. -/
theorem exists_crossing (Kp : Set G.Ed) (r : G.V) (A : Finset G.V) (hrA : r ∈ A) {v : G.V}
    (hv : ReflTransGen (G.KeptAdj Kp) r v) :
    v ∈ A ∨ ∃ e ∈ Kp, ∃ u ∉ A, (G.src e ∈ A ∧ G.tgt e = u) ∨ (G.tgt e ∈ A ∧ G.src e = u) := by
  classical
  induction hv with
  | refl => exact Or.inl hrA
  | @tail x y _ hxy ih =>
    rcases ih with hx | hcr
    · obtain ⟨e, he, h⟩ := hxy
      by_cases hy : y ∈ A
      · exact Or.inl hy
      · refine Or.inr ⟨e, he, y, hy, ?_⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1 ▸ hx, h2⟩
        · exact Or.inr ⟨h1 ▸ hx, h2⟩
    · exact Or.inr hcr

/-- **Spanning trees.** In an embedded smooth graph with finitely many vertices in which every
vertex is joined to the root `r` by kept edges, there are tree edges `Tr ⊆ Kp` and smooth tree
paths `τ v` inside the tree edges with `τ (src e) ⬝ e ≃ τ (tgt e)` on tree edges and
`τ r ≃ refl`. -/
theorem exists_spanningTree [Finite G.V] (Kp : Set G.Ed) (r : G.V)
    (hconn : ∀ v, ReflTransGen (G.KeptAdj Kp) r v) :
    ∃ (τ : ∀ v, Path (G.pos r) (G.pos v)) (Tr : Set G.Ed), Tr ⊆ Kp ∧
      (∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend) ∧
      (∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r}) ∧
      (∀ e ∈ Tr, ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e))) ∧
      (τ r).Homotopic (Path.refl _) := by
  classical
  let : Fintype G.V := Fintype.ofFinite _
  have hjoin : ∀ v, Nonempty (Path (G.pos r) (G.pos v)) := by
    intro v
    induction hconn v with
    | refl => exact ⟨Path.refl _⟩
    | tail _ hxy ih =>
      obtain ⟨γ⟩ := ih
      obtain ⟨e, -, h⟩ := hxy
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨γ.trans ((G.arc e).cast (congrArg G.pos h1.symm) (congrArg G.pos h2.symm))⟩
      · exact ⟨γ.trans ((G.arc e).symm.cast (congrArg G.pos h1.symm)
          (congrArg G.pos h2.symm))⟩
  have hbase : G.TreeOn Kp r {r} := by
    refine ⟨fun v => if h : v = r then (Path.refl (G.pos r)).cast rfl (congrArg G.pos h)
      else Classical.choice (hjoin v), ∅, empty_subset _, by simp, ?_, ?_, by simp, ?_⟩
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      simp only [dite_true]
      exact contMDiff_const
    · intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      simp only [dite_true]
      rintro _ ⟨t, rfl⟩
      exact Or.inr rfl
    · simp only [dite_true]
      rfl
  have hstep : ∀ k : ℕ, ∃ A : Finset G.V, r ∈ A ∧ G.TreeOn Kp r A ∧
      min k (Fintype.card G.V) ≤ A.card := by
    intro k
    induction k with
    | zero => exact ⟨{r}, Finset.mem_singleton_self r, hbase, by simp⟩
    | succ k ih =>
      obtain ⟨A, hrA, hA, hcard⟩ := ih
      by_cases hAu : A = Finset.univ
      · subst hAu
        exact ⟨_, hrA, hA, by rw [Finset.card_univ]; exact min_le_right _ _⟩
      · obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
          by_contra hcon
          push Not at hcon
          exact hAu (Finset.eq_univ_of_forall hcon)
        rcases G.exists_crossing Kp r A hrA (hconn v) with hvA | ⟨e, he, u, hu, hcross⟩
        · exact absurd hvA hv
        · refine ⟨insert u A, Finset.mem_insert_of_mem hrA,
            G.treeOn_insert Kp r A hA hrA e he u hu hcross, ?_⟩
          rw [Finset.card_insert_of_notMem hu]
          omega
  obtain ⟨A, -, hA, hcard⟩ := hstep (Fintype.card G.V)
  have hAu : A = Finset.univ := Finset.eq_univ_of_card A
    (le_antisymm (Finset.card_le_univ A) (by simpa using hcard))
  subst hAu
  obtain ⟨τ, Tr, hTrK, -, hsm, hrange, htree, hroot⟩ := hA
  exact ⟨τ, Tr, hTrK, fun v => hsm v (Finset.mem_univ v),
    fun v => hrange v (Finset.mem_univ v), htree, hroot⟩

end EmbeddedSmoothGraph

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.treeOn_insert
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.exists_crossing
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.exists_spanningTree
