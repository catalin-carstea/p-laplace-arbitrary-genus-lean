import GNGenericLoops
import GNHolForm

/-!
# Gunning–Narasimhan E5: hole-free compact sets from the compact double

The Runge set of `GNChain.P5LoopTopology` must have **no holes**: no component of its
complement in `S = X̂ ∖ {p}` may have compact closure. In the spine route this condition costs a
dual face chain and the index-2 handles. On the compact double it is free for preimages.

* `noHoles_preimage_of_isOpenMap`: if `f : X → Y` is continuous and open, `X` is locally
  connected, `Y` is Hausdorff and `L ⊆ Y` is closed with no holes, then `f⁻¹ L` has no holes.
  A relatively compact component `C` of `X ∖ f⁻¹ L` would have open image, closed in `Y ∖ L`
  because `f '' closure C` is compact. That image would contain the whole component of `f x` in
  `Y ∖ L`, which has compact closure.
* `interior_preimage_eq_empty_of_isOpenMap`: preimages of sets with empty interior under open
  maps have empty interior.
* `noHoles_of_isPreconnected_compl`: in a noncompact space, a compact set with preconnected
  complement has no holes (for instance a planar tree or a compact subset of a line in `ℂ`).
* `GNChain.exists_open_proper_holomorphic_doubleJ` (compact double, `M : Type`): the finite part
  `F` of a meromorphic function on `X̂` whose only pole is the puncture is `doubleJ`-holomorphic,
  open (Tau Ceti open mapping theorem) and proper on `S`.
* `GNChain.runge_hypotheses_preimage`: for such `F` and compact `L ⊆ ℂ` with empty interior and no
  holes, `F⁻¹ L` is compact, has empty interior and has no holes. These are exactly the
  hypotheses of `GNChain.RungeTheorem`.
* `GNChain.P5LoopTopologyOver` and `GNChain.p5_of_loopTopologyOver`: P5 from the Runge theorem
  and generating loops with private points lying over a hole-free planar set, without any
  `NoHoles` condition on the loops themselves.

## Remaining topological input (not proved here)

`P5LoopTopologyOver` with `F` from `exists_open_proper_holomorphic_doubleJ` and `L` a planar tree
through the critical values of `F` comes down to two facts:

* (a) `S ∖ F⁻¹ L → ℂ ∖ L` is a finite unbranched covering of a punctured disc, connected
  because the only pole of `F` is the puncture. So every loop of `S` is homotopic into
  `F⁻¹ L`. This needs covering-space path lifting (Mathlib's `IsCoveringMap`) and the local
  normal form `F = c + w^e` at critical points (Tau Ceti `LocalNormalForm`).
* (b) The fundamental cycles of a spanning tree of the graph `F⁻¹ L` generate its `π₁`, and each
  owns a non-tree edge, hence two private regular points.

Fact (b) is the `GNSpine*` tree-path machinery without the dual chain.
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a locally connected space, a point of the closure of a component of an open set `U`
which lies in `U` lies in that component. -/
theorem closure_connectedComponentIn_inter_subset {U : Set X} {x : X} :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := by
  rintro c ⟨hc, hcU⟩
  by_cases hx : x ∈ U
  · have hpc : IsPreconnected (insert c (connectedComponentIn U x)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset_iff.2 ⟨hc, subset_closure⟩)
    have hsub := hpc.subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset_iff.2 ⟨hcU, connectedComponentIn_subset _ _⟩)
    exact hsub (mem_insert _ _)
  · rw [connectedComponentIn_eq_empty hx, closure_empty] at hc
    exact hc.elim

/-- **No holes pull back under open maps.** Let `f : X → Y` be continuous and open, with `X`
locally connected and `Y` Hausdorff. If `L ⊆ Y` is closed and has no holes, then neither has
`f⁻¹ L`. -/
theorem noHoles_preimage_of_isOpenMap [LocallyConnectedSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (ho : IsOpenMap f) {L : Set Y} (hL : IsClosed L) (hLh : NoHoles L) :
    NoHoles (f ⁻¹' L) := by
  intro x hx hC
  set U : Set X := (f ⁻¹' L)ᶜ
  have hU : IsOpen U := (hL.preimage hf).isOpen_compl
  set C := connectedComponentIn U x
  have hCo : IsOpen C := hU.connectedComponentIn
  set E := f '' closure C
  have hEc : IsCompact E := hC.image hf
  have hEcl : IsClosed E := hEc.isClosed
  have hfx : f x ∈ Lᶜ := hx
  set D := connectedComponentIn Lᶜ (f x)
  have hDsub : D ⊆ f '' C := by
    have hfC : IsOpen (f '' C) := ho _ hCo
    have hsplit : D ⊆ f '' C ∪ Eᶜ := by
      intro y hy
      by_cases hyE : y ∈ E
      · left
        obtain ⟨c, hc, rfl⟩ := hyE
        have hyL : f c ∈ Lᶜ := connectedComponentIn_subset _ _ hy
        exact ⟨c, closure_connectedComponentIn_inter_subset ⟨hc, hyL⟩, rfl⟩
      · exact Or.inr hyE
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hfC
      hEcl.isOpen_compl ?_ hsplit ⟨f x, mem_connectedComponentIn hfx, x,
        mem_connectedComponentIn hx, rfl⟩
    exact Set.disjoint_compl_right_iff_subset.2 (image_mono subset_closure)
  exact hLh (f x) hfx (hEc.of_isClosed_subset isClosed_closure
    (closure_minimal (hDsub.trans (image_mono subset_closure)) hEcl))

/-- Preimages of sets with empty interior under open maps have empty interior. -/
theorem interior_preimage_eq_empty_of_isOpenMap {f : X → Y} (ho : IsOpenMap f) {L : Set Y}
    (hL : interior L = ∅) : interior (f ⁻¹' L) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have hsub : f '' interior (f ⁻¹' L) ⊆ interior L :=
    interior_maximal ((image_mono interior_subset).trans (image_preimage_subset f L))
      (ho _ isOpen_interior)
  rw [hL] at hsub
  exact hsub ⟨x, hx, rfl⟩

/-- In a noncompact space, a compact set with preconnected complement has no holes. -/
theorem noHoles_of_isPreconnected_compl [NoncompactSpace Y] {L : Set Y} (hL : IsCompact L)
    (hc : IsPreconnected Lᶜ) : NoHoles L := by
  intro y hy hcomp
  rw [hc.connectedComponentIn hy] at hcomp
  apply noncompact_univ Y
  have : (univ : Set Y) ⊆ L ∪ closure Lᶜ := fun z _ => by
    by_cases hz : z ∈ L
    · exact Or.inl hz
    · exact Or.inr (subset_closure hz)
  exact (hL.union hcomp).of_isClosed_subset isClosed_univ this

end Topology

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNNonvanishing GNHolForm
open TauCeti.RiemannSurface

section Over

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **The Runge hypotheses on preimages.** For a continuous open map `F : S → ℂ` with compact
preimages of compact sets and a compact `L ⊆ ℂ` with empty interior and no holes, `F⁻¹ L` is
compact, has empty interior and has no holes. -/
theorem runge_hypotheses_preimage (d : Data M) (b : Boundary M) {F : Punctured d b → ℂ}
    (hFc : Continuous F) (hFo : IsOpenMap F) (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L))
    {L : Set ℂ} (hLc : IsCompact L) (hLi : interior L = ∅) (hLh : NoHoles L) :
    IsCompact (F ⁻¹' L) ∧ interior (F ⁻¹' L) = ∅ ∧ NoHoles (F ⁻¹' L) := by
  have : LocallyConnectedSpace (Punctured d b) :=
    ChartedSpace.locallyConnectedSpace EM (Punctured d b)
  exact ⟨hFp L hLc, interior_preimage_eq_empty_of_isOpenMap hFo hLi,
    noHoles_preimage_of_isOpenMap hFc hFo hLc.isClosed hLh⟩

/-- **The loop topology of P5 over a hole-free planar set.** As `P5LoopTopology`, but instead
of `NoHoles` for the union of the pieces: a continuous open map `F : S → ℂ` with compact
preimages of compact sets, and a compact `L ⊆ ℂ` with empty interior and no holes, such that all
pieces lie in `F⁻¹ L`. -/
def P5LoopTopologyOver (d : Data M) (b : Boundary M) : Prop :=
  ∃ (F : Punctured d b → ℂ) (L : Set ℂ), Continuous F ∧ IsOpenMap F ∧
    (∀ L', IsCompact L' → IsCompact (F ⁻¹' L')) ∧ IsCompact L ∧ interior L = ∅ ∧ NoHoles L ∧
  ∃ (o : Punctured d b) (ι : Type v) (_ : Fintype ι) (n : ι → ℕ)
    (z : ∀ i, Fin (n i + 1) → Punctured d b) (h₀ : ∀ i, z i 0 = o)
    (h₁ : ∀ i, z i (Fin.last (n i)) = o)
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
      ∀ i k, range (Q i k) ⊆ F ⁻¹' L

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **Loop topology over a planar set + Runge theorem ⟹ `P5PrivatePieces`.** The Runge set is
`F⁻¹ L`, whose hypotheses come from `runge_hypotheses_preimage`. -/
theorem p5PrivatePieces_of_loopTopologyOver (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hT : P5LoopTopologyOver d b) (hR : RungeTheorem d b J) : P5PrivatePieces d b J := by
  obtain ⟨F, L, hFc, hFo, hFp, hLc, hLi, hLh, o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ,
    hreg, honce, hinj, hsub⟩ := hT
  obtain ⟨hKc, hKi, hKh⟩ := runge_hypotheses_preimage d b hFc hFo hFp hLc hLi hLh
  have hc : CompactSpace (F ⁻¹' L) := isCompact_iff_compactSpace.mp hKc
  exact ⟨o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg, honce, hinj, F ⁻¹' L, hc, hsub,
    hR _ hc hKi hKh⟩

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **Loop topology over a planar set + Runge theorem ⟹ P5.** -/
theorem p5_of_loopTopologyOver (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hT : P5LoopTopologyOver d b) (hR : RungeTheorem d b J) :
    P5 d b J :=
  p5_of_p5PrivatePieces d b J hJ (p5PrivatePieces_of_loopTopologyOver d b J hT hR)

end Over

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **An open proper holomorphic function on the punctured double.** For a compact connected
surface `M` with nonempty boundary and a smooth almost complex structure `J` on its double, the
finite part `F` of a meromorphic function on the double whose only pole is the puncture
(Tau Ceti Riemann–Roch) is `doubleJ`-holomorphic on `S`, an open map (Tau Ceti open mapping
theorem) and proper. -/
theorem exists_open_proper_holomorphic_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ∃ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F ∧ IsOpenMap F ∧
      ∀ L, IsCompact L → IsCompact (F ⁻¹' L) := by
  classical
  set A : AlmostComplexStructure (Space d) := ⟨J, hJ⟩
  have : CompactSpace (CRSurface A) := inferInstanceAs (CompactSpace (Space d))
  have : T2Space (CRSurface A) := inferInstanceAs (T2Space (Space d))
  have : ConnectedSpace (CRSurface A) := inferInstanceAs (ConnectedSpace (Space d))
  set p₀ : Space d := backPoint d b
  obtain ⟨f, hf⟩ := exists_meromorphic_unique_pole_of_finiteCohomology (toCRSurface A p₀)
  set F : CRSurface A → ℂ := f.finitePart
  set W : Set (Space d) := {p₀}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  have hFW : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A y) := fun y hy =>
    f.mdifferentiableAt_finitePart (fun h => hy ((hf _).1 h))
  have hSW : ∀ q : Punctured d b, q.val ∈ W := fun q => q.2
  set G : Space d → ℂ := F ∘ toCRSurface A
  set Fs : Punctured d b → ℂ := fun y => G y.val
  have hGsm : ∀ y ∈ W, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ G y := fun y hy =>
    (readout_at A hW hFW hy (mem_crChartAt_source A y)).1
  have hFs : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ Fs := fun q =>
    contMDiffAt_comp_val (Punctured d b) (hGsm q.val (hSW q))
  have hdFs : ∀ (q : Punctured d b) (v : EM), cDeriv (I := I₂) Fs q v = crDeriv G q.val v :=
    fun q v => cDeriv_comp_val (Punctured d b) ((hGsm q.val (hSW q)).mdifferentiableAt
      (by simp)) v
  have hhol : IsHolomorphicFun (doubleJ b J) Fs := by
    refine ⟨hFs, fun q v => ?_⟩
    rw [hdFs, hdFs]
    exact cr_readout_at A hW hFW (hSW q) v
  -- values: off the puncture `f` is the coercion of its finite part
  have hne : ∀ y : Space d, y ≠ p₀ → f (toCRSurface A y) ≠ OnePoint.infty := fun y hy h =>
    hy ((hf _).1 h)
  have hcoe : ∀ q : Punctured d b, ((Fs q : ℂ) : OnePoint ℂ) = f (toCRSurface A q.val) :=
    fun q => MeromorphicFunction.coe_finitePart (hne q.val q.2)
  -- `f` is not constant: it is `∞` only at the puncture
  have hchart := (chartAt ℂ (toCRSurface A p₀)).nhdsNE_neBot
    (mem_chart_source ℂ (toCRSurface A p₀))
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem
    (self_mem_nhdsWithin : ({toCRSurface A p₀}ᶜ : Set (CRSurface A)) ∈ 𝓝[≠] (toCRSurface A p₀))
  have hnc : ∃ x x', f x ≠ f x' :=
    ⟨toCRSurface A p₀, y, fun h => hy ((hf y).1 (h ▸ (hf _).2 rfl))⟩
  set FH := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hnc
  have hopen : IsOpenMap (f : CRSurface A → OnePoint ℂ) :=
    isOpenMap_of_forall_not_eventuallyConst f.mdifferentiable fun x => FH.not_eventuallyConst x
  refine ⟨Fs, hhol, ?_, ?_⟩
  · intro U hU
    have hU1 : IsOpen (Subtype.val '' U) := (Punctured d b).isOpen.isOpenMap_subtype_val _ hU
    have hU2 : IsOpen (toCRSurface A '' (Subtype.val '' U)) :=
      (toCRSurface A).isOpenMap _ hU1
    have hU3 : IsOpen ((f : CRSurface A → OnePoint ℂ) '' (toCRSurface A '' (Subtype.val '' U))) :=
      hopen _ hU2
    have heq : Fs '' U = ((↑) : ℂ → OnePoint ℂ) ⁻¹'
        ((f : CRSurface A → OnePoint ℂ) '' (toCRSurface A '' (Subtype.val '' U))) := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨toCRSurface A q.val, ⟨q.val, ⟨q, hq, rfl⟩, rfl⟩, (hcoe q).symm⟩
      · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hw⟩
        exact ⟨q, hq, OnePoint.coe_injective ((hcoe q).trans hw)⟩
    rw [heq]
    exact hU3.preimage OnePoint.continuous_coe
  · intro L hL
    set L' : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' L
    have hL' : IsCompact L' := hL.image OnePoint.continuous_coe
    set Y : Set (Space d) := (fun x => f (toCRSurface A x)) ⁻¹' L'
    have hYc : IsCompact Y :=
      (hL'.isClosed.preimage (f.mdifferentiable.continuous.comp
        (toCRSurface A).continuous)).isCompact
    have hYp : p₀ ∉ Y := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w (hw.trans ((hf _).2 rfl))
    have hpre : Fs ⁻¹' L = Subtype.val ⁻¹' Y := by
      ext q
      simp only [mem_preimage, Y, L']
      rw [← hcoe q]
      exact (OnePoint.coe_injective.mem_set_image).symm
    rw [hpre, Subtype.isCompact_iff]
    convert hYc using 1
    ext w
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hw
      have hwp : w ≠ p₀ := fun h => hYp (h ▸ hw)
      exact ⟨⟨w, hwp⟩, hw, rfl⟩

/-- **P5 on the compact double from the Runge theorem and loops over a planar set.** With `F`
from `exists_open_proper_holomorphic_doubleJ`: generating loops with private points inside
`F⁻¹ L` for some compact `L ⊆ ℂ` with empty interior and no holes, plus the Runge theorem, give
P5. -/
theorem p5_of_planarLoops_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hR : RungeTheorem d b J)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) →
      ∃ L : Set ℂ, IsCompact L ∧ interior L = ∅ ∧ NoHoles L ∧
      ∃ (o : Punctured d b) (ι : Type) (_ : Fintype ι) (n : ι → ℕ)
        (z : ∀ i, Fin (n i + 1) → Punctured d b) (h₀ : ∀ i, z i 0 = o)
        (h₁ : ∀ i, z i (Fin.last (n i)) = o)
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
          ∀ i k, range (Q i k) ⊆ F ⁻¹' L) :
    P5 d b J := by
  obtain ⟨F, hF, hFo, hFp⟩ := exists_open_proper_holomorphic_doubleJ d b J hJ
  obtain ⟨L, hLc, hLi, hLh, rest⟩ := hT F hF hFo hFp
  exact p5_of_loopTopologyOver d b J hJ ⟨F, L, hF.1.continuous, hFo, hFp, hLc, hLi, hLh, rest⟩ hR

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.closure_connectedComponentIn_inter_subset
#print axioms PLaplaceGenus.GNIntegrate.noHoles_preimage_of_isOpenMap
#print axioms PLaplaceGenus.GNIntegrate.interior_preimage_eq_empty_of_isOpenMap
#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_isPreconnected_compl
#print axioms PLaplaceGenus.GNIntegrate.GNChain.runge_hypotheses_preimage
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5PrivatePieces_of_loopTopologyOver
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_loopTopologyOver
#print axioms PLaplaceGenus.GNIntegrate.GNChain.exists_open_proper_holomorphic_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_planarLoops_doubleJ
