import GNSpineTrees

/-!
# Spines, X: fundamental cycles of cotree edges

Let `G` be an embedded smooth graph with a root vertex `r`, base point `o = pos r`, and *tree
paths* `τ v : o ⟶ pos v` such that every tree edge `e ∈ Tr` satisfies
`τ (src e) ⬝ e ≃ τ (tgt e)`. For any loops at `o` which are walks along `G`, the class of each
loop is a product of the classes of the **fundamental cycles**
`cycleLoop e = τ (src e) ⬝ e ⬝ (τ (tgt e))⁻¹` of the edges it runs along; tree cycles are
trivial. Hence, if walks generate `π₁`, so do the cotree cycles
(`closure_cycleLoops_eq_top`).

Each cotree cycle is a loop of three smooth pieces whose middle piece is its own cotree edge:
its interior points are met by no other piece when the tree paths run inside the tree edges.
This supplies the private pieces of `P5LoopTopology` (`GNChain.p5LoopTopology_of_tree`). The
`NoHoles` hypothesis may be checked on any closed superset without interior
(`noHoles_of_subset_of_interior_eq_empty`).
-/

noncomputable section
open Set Function Topology TauCeti Relation CategoryTheory FundamentalGroupoid
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section NoHolesMono

variable {X : Type*} [TopologicalSpace X]

/-- **No holes passes to closed subsets of sets without interior.** -/
theorem noHoles_of_subset_of_interior_eq_empty [LocallyConnectedSpace X] {K K' : Set X}
    (hK'c : IsClosed K') (hK'K : K' ⊆ K) (hint : interior K = ∅) (hK : NoHoles K) :
    NoHoles K' := by
  intro x hx hc
  have hCo : IsOpen (connectedComponentIn K'ᶜ x) := hK'c.isOpen_compl.connectedComponentIn
  have hnot : ¬ connectedComponentIn K'ᶜ x ⊆ K := by
    intro hsub
    have := interior_maximal hsub hCo
    rw [hint] at this
    exact this (mem_connectedComponentIn hx)
  obtain ⟨y, hyC, hyK⟩ := not_subset.mp hnot
  have hsub : connectedComponentIn Kᶜ y ⊆ connectedComponentIn K'ᶜ x := by
    rw [connectedComponentIn_eq hyC]
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr hK'K)
  exact hK y hyK (hc.of_isClosed_subset isClosed_closure (closure_mono hsub))

end NoHolesMono

section Groupoid

variable {X : Type*} [TopologicalSpace X]

/-- The class of a path in the fundamental groupoid. -/
def pathCls {a b : X} (p : Path a b) : mk a ⟶ mk b := Path.Homotopic.Quotient.mk p

theorem pathCls_trans {a b c : X} (p : Path a b) (q : Path b c) :
    pathCls (p.trans q) = pathCls p ≫ pathCls q := rfl

theorem pathCls_refl (a : X) : pathCls (Path.refl a) = 𝟙 (mk a) := rfl

theorem pathCls_symm {a b : X} (p : Path a b) : pathCls p.symm = inv (pathCls p) := by
  rw [← Groupoid.inv_eq_inv]
  rfl

theorem pathCls_eq {a b : X} {p q : Path a b} (h : p.Homotopic q) : pathCls p = pathCls q :=
  Path.Homotopic.Quotient.eq.mpr h

/-- **Telescoping along a concatenation.** For any transport `T v : o ⟶ pos v`, the conjugated
class of a concatenation along vertices `w` lies in `H` as soon as the conjugated class of each
piece does. -/
theorem concat_mem_of_pieces {V : Type*} (pos : V → X) {o : X} (T : ∀ v, mk o ⟶ mk (pos v))
    (H : Subgroup (FundamentalGroup X o)) {n : ℕ} (w : Fin (n + 1) → V)
    (Q : ∀ k : Fin n, Path (pos (w k.castSucc)) (pos (w k.succ)))
    (hQ : ∀ k, End.of (T (w k.castSucc) ≫ pathCls (Q k) ≫ inv (T (w k.succ))) ∈ H) :
    End.of (T (w 0) ≫ pathCls (Path.concat (pos ∘ w) Q) ≫ inv (T (w (Fin.last n)))) ∈ H := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    change End.of (T (w 0) ≫ 𝟙 _ ≫ inv (T (w 0))) ∈ H
    simp only [Category.id_comp, IsIso.hom_inv_id]
    exact H.one_mem
  | succ n ih =>
    have h₁ := ih (w ∘ Fin.castSucc) (fun k => Q k.castSucc) (fun k => hQ k.castSucc)
    have h₂ := hQ (Fin.last n)
    have h := H.mul_mem h₂ h₁
    rw [Path.concat_succ]
    convert h using 1
    refine (show _ = End.of ((T (w 0) ≫ pathCls (Path.concat (pos ∘ w ∘ Fin.castSucc)
      fun k => Q k.castSucc) ≫ inv (T (w (Fin.last n).castSucc))) ≫
      (T (w (Fin.last n).castSucc) ≫ pathCls (Q (Fin.last n)) ≫
        inv (T (w (Fin.last (n + 1)))))) from ?_)
    congr 1
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    show T (w 0) ≫ (pathCls (Path.concat (pos ∘ w ∘ Fin.castSucc) fun k => Q k.castSucc) ≫
      pathCls (Q (Fin.last n))) ≫ inv (T (w (Fin.last (n + 1)))) = _
    rw [Category.assoc]

end Groupoid

namespace EmbeddedSmoothGraph

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] (G : EmbeddedSmoothGraph X)
  {r : G.V} (τ : ∀ v, Path (G.pos r) (G.pos v))

/-- The **fundamental cycle** of an edge: `τ (src e) ⬝ e ⬝ (τ (tgt e))⁻¹`. -/
def cycleLoop (e : G.Ed) : Path (G.pos r) (G.pos r) :=
  ((τ (G.src e)).trans (G.arc e)).trans (τ (G.tgt e)).symm

theorem pathCls_cycleLoop (e : G.Ed) : pathCls (G.cycleLoop τ e) =
    pathCls (τ (G.src e)) ≫ pathCls (G.arc e) ≫ inv (pathCls (τ (G.tgt e))) := by
  rw [cycleLoop, pathCls_trans, pathCls_trans, pathCls_symm, Category.assoc]

/-- A piece run forwards along `e` contributes the cycle of `e`. -/
theorem factor_fwd {u u' : G.V} (hu : u = G.src e) (hu' : u' = G.tgt e)
    (q : Path (G.pos u) (G.pos u')) (hq : ∀ t, q.extend t = (G.arc e).extend t) :
    End.of (pathCls (τ u) ≫ pathCls q ≫ inv (pathCls (τ u'))) =
      FundamentalGroup.fromPath ⟦G.cycleLoop τ e⟧ := by
  subst hu hu'
  have hqe : q = G.arc e := by
    ext t
    rw [← Path.extend_extends', ← Path.extend_extends', hq]
  subst hqe
  change _ = End.of (pathCls (G.cycleLoop τ e))
  rw [pathCls_cycleLoop]

/-- A piece run backwards along `e` contributes the inverse cycle of `e`. -/
theorem factor_bwd {u u' : G.V} (hu : u = G.tgt e) (hu' : u' = G.src e)
    (q : Path (G.pos u) (G.pos u')) (hq : ∀ t, q.extend t = (G.arc e).extend (1 - t)) :
    End.of (pathCls (τ u) ≫ pathCls q ≫ inv (pathCls (τ u'))) =
      (FundamentalGroup.fromPath ⟦G.cycleLoop τ e⟧)⁻¹ := by
  subst hu hu'
  have hqe : q = (G.arc e).symm := by
    ext t
    rw [← Path.extend_extends', ← Path.extend_extends', hq, Path.extend_symm_apply]
  subst hqe
  refine eq_inv_of_mul_eq_one_left ?_
  change End.of ((pathCls (G.cycleLoop τ e)) ≫ _) = 1
  rw [pathCls_cycleLoop, pathCls_symm]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id]
  rfl

/-- A tree edge has a trivial cycle. -/
theorem cycleLoop_tree {e : G.Ed} (h : ((τ (G.src e)).trans (G.arc e)).Homotopic (τ (G.tgt e))) :
    FundamentalGroup.fromPath ⟦G.cycleLoop τ e⟧ = 1 := by
  change End.of (pathCls (G.cycleLoop τ e)) = 1
  rw [pathCls_cycleLoop, ← Category.assoc, ← pathCls_trans, pathCls_eq h, IsIso.hom_inv_id]
  rfl

/-- **Cotree cycles generate.** If loops at the root which are walks along `G` generate the
fundamental group, then so do the fundamental cycles of the edges outside a set `Tr` of tree
edges. -/
theorem closure_cycleLoops_eq_top (Tr Kp : Set G.Ed)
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
        (congrArg G.pos (h₁ i)).symm⟧)) = ⊤) :
    Subgroup.closure (range (fun e : {e // e ∈ Kp ∧ e ∉ Tr} =>
      FundamentalGroup.fromPath ⟦G.cycleLoop τ e.1⟧)) = ⊤ := by
  set H := Subgroup.closure (range (fun e : {e // e ∈ Kp ∧ e ∉ Tr} =>
    FundamentalGroup.fromPath ⟦G.cycleLoop τ e.1⟧))
  have hcyc : ∀ e ∈ Kp, FundamentalGroup.fromPath ⟦G.cycleLoop τ e⟧ ∈ H := by
    intro e heK
    by_cases he : e ∈ Tr
    · rw [cycleLoop_tree G τ (htree e he)]; exact H.one_mem
    · exact Subgroup.subset_closure ⟨⟨e, heK, he⟩, rfl⟩
  let T : ∀ v, FundamentalGroupoid.mk (G.pos r) ⟶ FundamentalGroupoid.mk (G.pos v) := fun v => pathCls (τ v)
  have hpiece : ∀ i k, End.of (T (w i k.castSucc) ≫ pathCls (Q i k) ≫ inv (T (w i k.succ)))
      ∈ H := by
    intro i k
    cases hr : rev i k
    · obtain ⟨hu, hu'⟩ := (hends i k).1 hr
      rw [factor_fwd G τ hu hu' (Q i k) (fun t => by rw [hwalk i k t, hr]; rfl)]
      exact hcyc _ (hKp i k)
    · obtain ⟨hu, hu'⟩ := (hends i k).2 hr
      rw [factor_bwd G τ hu hu' (Q i k) (fun t => by rw [hwalk i k t, hr]; rfl)]
      exact H.inv_mem (hcyc _ (hKp i k))
  have hT : T r = 𝟙 _ := pathCls_eq hroot
  have hloop : ∀ i, FundamentalGroup.fromPath ⟦(Path.concat (G.pos ∘ w i) (Q i)).cast
      (congrArg G.pos (h₀ i)).symm (congrArg G.pos (h₁ i)).symm⟧ ∈ H := by
    intro i
    have h := concat_mem_of_pieces G.pos T H (w i) (Q i) (hpiece i)
    have key : ∀ (u u' : G.V) (hu : u = r) (hu' : u' = r) (p : Path (G.pos u) (G.pos u')),
        End.of (T u ≫ pathCls p ≫ inv (T u')) ∈ H →
        FundamentalGroup.fromPath ⟦p.cast (congrArg G.pos hu).symm (congrArg G.pos hu').symm⟧
          ∈ H := by
      rintro u u' rfl rfl p hp
      rw [hT] at hp
      simp only [Category.id_comp, IsIso.inv_id, Category.comp_id] at hp
      exact hp
    exact key _ _ (h₀ i) (h₁ i) _ h
  apply top_unique
  rw [← hgen]
  exact (Subgroup.closure_le H).mpr (range_subset_iff.mpr hloop)

end EmbeddedSmoothGraph

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_subset_of_interior_eq_empty
#print axioms PLaplaceGenus.GNIntegrate.pathCls_symm
#print axioms PLaplaceGenus.GNIntegrate.concat_mem_of_pieces
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.pathCls_cycleLoop
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.factor_fwd
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.factor_bwd
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.cycleLoop_tree
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.closure_cycleLoops_eq_top
