import GNP5Over
import GNP5LoopsGraph
import TauCeti.Analysis.Complex.RiemannSurface.Ramification
import TauCeti.Topology.Covering.Proper

/-!
# The proper holomorphic map of the compact double is a covering off finitely many values

For the open proper holomorphic `F : S → ℂ` of `GNChain.exists_open_proper_holomorphic_doubleJ`
(finite part of a meromorphic function on the compact double with only pole at the puncture),
the Tau Ceti local multiplicity has finitely many ramification points
(`FiniteHolomorphicMap.finite_setOf_one_lt_localMultiplicity`), and at every other point `F` is
injective near the point. Hence:

* `GNChain.exists_open_proper_holomorphic_doubleJ_locInj`: there is a holomorphic, open, proper
  `F` and a finite `B ⊆ ℂ` (its finite branch values) such that `F` is locally injective at every
  point not over `B`.
* `isLocalHomeomorphOn_of_locInj`, `isCoveringMapOn_of_locInj`: a continuous open map with
  compact preimages of compact sets, locally injective off `F⁻¹ B`, is a covering over every
  open `s ⊆ ℂ` disjoint from `B` (Tau Ceti
  `IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage`).
* `GNChain.p5_of_doubleJ_over_locInj`: P5 on the compact double from the two inputs over every
  such `F` with this extra covering structure (a weaker requirement than
  `GNChain.p5_of_doubleJ_over`).
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Cover

variable {X : Type*} [TopologicalSpace X]

/-- A continuous open map which is injective near every point of `t` is a local homeomorphism
on `t`. -/
theorem isLocalHomeomorphOn_of_locInj {F : X → ℂ} (hFc : Continuous F) (hFo : IsOpenMap F)
    {t : Set X} (hinj : ∀ q ∈ t, ∃ U ∈ 𝓝 q, InjOn F U) : IsLocalHomeomorphOn F t := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  obtain ⟨U, hU, hU'⟩ := hinj x hx
  refine ⟨interior U, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU),
    .of_continuous_injective_isOpenMap (hFc.comp continuous_subtype_val)
      ((hU'.mono interior_subset).injective) ?_⟩
  exact hFo.comp isOpen_interior.isOpenMap_subtype_val

/-- **Coverings off the branch values.** A continuous open map `F : X → ℂ` on a Hausdorff space
with compact preimages of compact sets, injective near every point not over a set `B`, is a
covering map over every open `s ⊆ ℂ` disjoint from `B`. -/
theorem isCoveringMapOn_of_locInj [T2Space X] {F : X → ℂ} (hFc : Continuous F)
    (hFo : IsOpenMap F) (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)) {B : Set ℂ}
    (hinj : ∀ q, F q ∉ B → ∃ U ∈ 𝓝 q, InjOn F U) {s : Set ℂ} (hs : IsOpen s)
    (hsB : Disjoint s B) : IsCoveringMapOn F s :=
  IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hs
    (isLocalHomeomorphOn_of_locInj hFc hFo fun q hq =>
      hinj q fun hB => hsB.ne_of_mem hq hB rfl)
    fun K _ hK => hFp K hK

end Cover

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNNonvanishing GNHolForm
open TauCeti.RiemannSurface

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **An open proper holomorphic function with finitely many branch values.** As
`exists_open_proper_holomorphic_doubleJ`, and moreover there is a finite `B ⊆ ℂ` such that `F` is
injective near every point not over `B`. -/
theorem exists_open_proper_holomorphic_doubleJ_locInj (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ∃ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F ∧ IsOpenMap F ∧
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) ∧
      ∃ B : Set ℂ, B.Finite ∧ ∀ q, F q ∉ B → ∃ U ∈ 𝓝 q, InjOn F U := by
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
  refine ⟨Fs, hhol, ?_, ?_, ?_⟩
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
  · -- finitely many branch values, and local injectivity off them
    have : CompactSpace (CRSurface A) := inferInstance
    have : PreconnectedSpace (CRSurface A) := inferInstance
    have hfin := FH.finite_setOf_one_lt_localMultiplicity
    refine ⟨((↑) : ℂ → OnePoint ℂ) ⁻¹' (FH '' {x | 1 < localMultiplicity FH x}),
      (hfin.image _).preimage OnePoint.coe_injective.injOn, fun q hq => ?_⟩
    set x := toCRSurface A q.val
    have hx1 : localMultiplicity FH x = 1 := by
      have hpos := localMultiplicity_pos FH x
      by_contra hne
      exact hq ⟨x, lt_of_le_of_ne hpos (Ne.symm hne), (hcoe q).symm⟩
    obtain ⟨U, hU, hinj⟩ :=
      (localMultiplicity_eq_one_iff (.of_forall fun z => FH.holomorphic z)).1 hx1
    have hcont : Continuous (fun q : Punctured d b => toCRSurface A q.val) :=
      (toCRSurface A).continuous.comp continuous_subtype_val
    refine ⟨(fun q : Punctured d b => toCRSurface A q.val) ⁻¹' U,
      hcont.continuousAt.preimage_mem_nhds hU, fun q₁ h₁ q₂ h₂ h12 => ?_⟩
    have hf12 : FH (toCRSurface A q₁.val) = FH (toCRSurface A q₂.val) := by
      change f (toCRSurface A q₁.val) = f (toCRSurface A q₂.val)
      rw [← hcoe, ← hcoe]
      exact congrArg _ h12
    have := hinj h₁ h₂ hf12
    exact Subtype.ext ((toCRSurface A).injective this)

/-- **P5 on the compact double from the inputs over proper holomorphic maps with finitely many
branch values.** As `p5_of_doubleJ_over`, but the two inputs are only needed for those `F` that
are moreover locally injective off the preimage of a finite set. -/
theorem p5_of_doubleJ_over_locInj (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) →
      (∃ B : Set ℂ, B.Finite ∧ ∀ q, F q ∉ B → ∃ U ∈ 𝓝 q, InjOn F U) →
      P5LoopsOver d b F ∧ RungeOverPreimages d b J F) :
    P5 d b J := by
  obtain ⟨F, hF, hFo, hFp, hB⟩ := exists_open_proper_holomorphic_doubleJ_locInj d b J hJ
  obtain ⟨hT, hR⟩ := h F hF hFo hFp hB
  exact p5_of_loopsOver_rungeOver d b J hJ hFp hT hR

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.isLocalHomeomorphOn_of_locInj
#print axioms PLaplaceGenus.GNIntegrate.isCoveringMapOn_of_locInj
#print axioms PLaplaceGenus.GNIntegrate.GNChain.exists_open_proper_holomorphic_doubleJ_locInj
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_over_locInj
