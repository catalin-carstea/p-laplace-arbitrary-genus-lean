import GNSpineTreeP5
import GNP5Star

/-!
# P5 loops over a planar set from a spanning tree of a graph in `F⁻¹ L`

`GNChain.P5LoopsOver d b F` asks for based smooth-piece loops in `F⁻¹ L` generating `π₁(S)`,
each with two private regular points, for some compact `L ⊆ ℂ` with empty interior and no holes.
The fundamental cycles of the kept cotree edges of an embedded smooth graph supply exactly this
data (`GNSpineTreeP5`), and here no `NoHoles` condition on the graph is needed: it suffices that
the kept edges lie in `F⁻¹ L`.

* `GNChain.exists_treeLoops`: the cotree cycle loops of a spanning tree, with their private
  points, all of whose pieces lie in the kept graph.
* `GNChain.p5LoopsOver_of_tree`: **`P5LoopsOver` from a spanning tree** of an embedded smooth
  graph whose kept edges lie in `F⁻¹ L`.
* `GNChain.p5LoopsOver_of_starTree`: the same with `L = ⋃ c ∈ s, [c₀, c]` a planar star, whose
  planar hypotheses are `planarStar_hypotheses`.
* `GNChain.StarTreeOver d b F`: the remaining premise in graph form, and
  `GNChain.p5LoopsOver_of_starTreeOver`.
-/

noncomputable section
open Set Function Topology TauCeti Relation CategoryTheory FundamentalGroupoid
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension PeriodTopology EmbeddedSmoothGraph

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- **Cotree loops of a spanning tree, from generating cotree cycles.** For an embedded smooth
graph with finitely many edges, kept edges `Kp ⊇ Tr`, a root `r` and smooth tree paths inside the
tree edges, if the fundamental cycles of the kept cotree edges generate `π₁`, then, written as
loops of three smooth pieces, they have two private regular points each, and all their pieces
lie in the kept graph together with the root. -/
theorem exists_treeLoops_of_cycles (d : Data M) (b : Boundary M)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
    (hcyc : Subgroup.closure (range (fun e : {e // e ∈ Kp ∧ e ∉ Tr} =>
      FundamentalGroup.fromPath ⟦G.cycleLoop τ e.1⟧)) = ⊤) :
    ∃ (ι : Type v) (_ : Fintype ι) (n : ι → ℕ)
      (z : ∀ i, Fin (n i + 1) → Punctured d b) (h₀ : ∀ i, z i 0 = G.pos r)
      (h₁ : ∀ i, z i (Fin.last (n i)) = G.pos r)
      (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ)),
      (∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend) ∧
      Subgroup.closure (range (fun i => FundamentalGroup.fromPath
        ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤ ∧
      ∃ (κ : ∀ a : ι × Fin 2, Fin (n a.1)) (τ : ι × Fin 2 → ℝ),
        (∀ a, τ a ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a, Manifold.curveVelocity I₂ (Q a.1 (κ a)).extend (τ a) ≠ 0) ∧
        (∀ a j k, ∀ t ∈ Icc (0 : ℝ) 1,
          (Q j k).extend t = (Q a.1 (κ a)).extend (τ a) →
            (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨a.1, κ a⟩ ∧ t = τ a) ∧
        Injective (fun a => (Q a.1 (κ a)).extend (τ a)) ∧
        ∀ i k, range (Q i k) ⊆ G.keptSupport Kp ∪ {G.pos r} := by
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
  have hQ1 : ∀ i : ιc, Qc i 1 = G.arc i.down.1 := fun _ => rfl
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
    rw [← hcyc]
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
  -- the pieces lie in the kept graph
  have hsub : ∀ i k, range (Qc i k) ⊆ G.keptSupport Kp ∪ {o} := by
    have hTK : G.keptSupport Tr ∪ {o} ⊆ G.keptSupport Kp ∪ {o} :=
      union_subset_union_left _ (iUnion₂_subset fun e he =>
        subset_iUnion₂_of_subset e (hTrKp he) subset_rfl)
    intro i k
    fin_cases k
    · exact (hτr _).trans hTK
    · refine subset_union_of_subset_left ?_ _
      intro x hx
      exact mem_iUnion₂.mpr ⟨i.down.1, i.down.2.1, hx⟩
    · change range (τ (G.tgt i.down.1)).symm ⊆ _
      rw [Path.symm_range]
      exact (hτr _).trans hTK
  obtain ⟨κ, τ', hτ', hr', honce, hinj⟩ :=
    exists_privatePoints_of_privatePieces Qc (fun _ => 1) hreg hpriv
  exact ⟨ιc, inferInstance, fun _ => 3, z, fun _ => rfl, fun _ => rfl, Qc, hsmooth, hgenc, κ, τ',
    hτ', hr', honce, hinj, hsub⟩

/-- **Cotree loops of a spanning tree.** For an embedded smooth graph with finitely many edges,
kept edges `Kp ⊇ Tr`, a root `r` and smooth tree paths inside the tree edges with
`τ (src e) ⬝ e ≃ τ (tgt e)` on tree edges, if walks along kept edges generate `π₁`, then the
fundamental cycles of the kept cotree edges are generating smooth-piece loops with two private
regular points each, all of whose pieces lie in the kept graph together with the root. -/
theorem exists_treeLoops (d : Data M) (b : Boundary M)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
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
    ∃ (ι : Type v) (_ : Fintype ι) (n : ι → ℕ)
      (z : ∀ i, Fin (n i + 1) → Punctured d b) (h₀ : ∀ i, z i 0 = G.pos r)
      (h₁ : ∀ i, z i (Fin.last (n i)) = G.pos r)
      (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ)),
      (∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend) ∧
      Subgroup.closure (range (fun i => FundamentalGroup.fromPath
        ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤ ∧
      ∃ (κ : ∀ a : ι × Fin 2, Fin (n a.1)) (τ : ι × Fin 2 → ℝ),
        (∀ a, τ a ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a, Manifold.curveVelocity I₂ (Q a.1 (κ a)).extend (τ a) ≠ 0) ∧
        (∀ a j k, ∀ t ∈ Icc (0 : ℝ) 1,
          (Q j k).extend t = (Q a.1 (κ a)).extend (τ a) →
            (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨a.1, κ a⟩ ∧ t = τ a) ∧
        Injective (fun a => (Q a.1 (κ a)).extend (τ a)) ∧
        ∀ i k, range (Q i k) ⊆ G.keptSupport Kp ∪ {G.pos r} :=
  exists_treeLoops_of_cycles d b G r τ hτs Tr Kp hTrKp hτr hro
    (G.closure_cycleLoops_eq_top τ Tr Kp htree hroot n w h₀ h₁ Q edge rev hwalk hKp hends hgen)

/-- **`P5LoopsOver` from a spanning tree.** For a compact `L ⊆ ℂ` with empty interior and no
holes, an embedded smooth graph with finitely many edges in the punctured double whose kept edges
and root lie in `F⁻¹ L`, with spanning-tree data as in `exists_treeLoops` and walks along kept
edges generating `π₁`, gives `P5LoopsOver d b F`. -/
theorem p5LoopsOver_of_tree (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ)
    {L : Set ℂ} (hLc : IsCompact L) (hLi : interior L = ∅) (hLh : NoHoles L)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hKpL : ∀ e ∈ Kp, range (G.arc e) ⊆ F ⁻¹' L) (hrL : F (G.pos r) ∈ L)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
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
    P5LoopsOver d b F := by
  obtain ⟨ιc, hι, nc, z, hz₀, hz₁, Qc, hsmooth, hgenc, κ, τ', hτ', hr', honce, hinj, hsub⟩ :=
    exists_treeLoops d b G r τ hτs Tr Kp hTrKp hτr hro htree hroot n w h₀ h₁ Q edge rev hwalk
      hKp hends hgen
  have hKL : G.keptSupport Kp ∪ {G.pos r} ⊆ F ⁻¹' L :=
    union_subset (iUnion₂_subset fun e he => hKpL e he) (singleton_subset_iff.mpr hrL)
  exact ⟨L, hLc, hLi, hLh, G.pos r, ιc, hι, nc, z, hz₀, hz₁, Qc, hsmooth, hgenc, κ, τ', hτ', hr',
    honce, hinj, fun i k => (hsub i k).trans hKL⟩

/-- **`P5LoopsOver` over a planar star.** As `p5LoopsOver_of_tree` with
`L = ⋃ c ∈ s, [c₀, c]` for a finite `s ⊆ ℂ`. -/
theorem p5LoopsOver_of_starTree (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ)
    (s : Finset ℂ) (c₀ : ℂ)
    (G : EmbeddedSmoothGraph (Punctured d b)) [Finite G.Ed] (r : G.V)
    (τ : ∀ v, Path (G.pos r) (G.pos v)) (hτs : ∀ v, ContMDiff 𝓘(ℝ) I₂ ∞ (τ v).extend)
    (Tr Kp : Set G.Ed) (hTrKp : Tr ⊆ Kp)
    (hKpL : ∀ e ∈ Kp, range (G.arc e) ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c)
    (hrL : F (G.pos r) ∈ ⋃ c ∈ s, segment ℝ c₀ c)
    (hτr : ∀ v, range (τ v) ⊆ G.keptSupport Tr ∪ {G.pos r})
    (hro : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, (G.arc e).extend s ≠ G.pos r)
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
    P5LoopsOver d b F := by
  obtain ⟨hLc, hLi, hLh⟩ := planarStar_hypotheses s c₀
  exact p5LoopsOver_of_tree d b F hLc hLi hLh G r τ hτs Tr Kp hTrKp hKpL hrL hτr hro htree hroot
    n w h₀ h₁ Q edge rev hwalk hKp hends hgen

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.GNChain.exists_treeLoops_of_cycles
#print axioms PLaplaceGenus.GNIntegrate.GNChain.exists_treeLoops
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOver_of_tree
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOver_of_starTree
