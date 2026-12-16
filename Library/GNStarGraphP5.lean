import GNStarGraphSmooth

/-!
# Star graphs over a proper map, IV: P5 and the immersion from the capture premise

On the compact double, the finite part `F` of a meromorphic function with its only pole at the
puncture is holomorphic, open and proper with finite fibres, and injective near every point not
over a finite set `B` of branch values (`GNChain.exists_open_proper_finite_holomorphic_doubleJ_locInj`).
For the tips `s = B ∪ {0}` and a generic centre `c₀` in the (open) range of `F`, the lifted star
of `GNStarGraphBuild` gives `GNChain.StarGraphLoops d b F` from

* `StarLoopsCapture F` (topological: `F⁻¹ L` is path connected and captures loops), and
* `LiftSmoothness F` (analytic: lifts of flat rays are smooth),

(`GNChain.starGraphLoops_of_capture`). For this `F`, `LiftSmoothness F` is proved from Tau
Ceti's local normal form (`GNStarGraphSmooth`) inside
`GNChain.exists_open_proper_finite_holomorphic_doubleJ_locInj`, so P5
(`GNChain.p5_of_starLoopsCapture`) and the immersion (`GNChain.immersion_of_starLoopsCapture`)
need only the capture premise.
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace Relation
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNNonvanishing GNHolForm
open TauCeti.RiemannSurface

section Graph

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- **`StarGraphLoops` from the capture premise and smooth lifts.** For a holomorphic, open,
proper `F : S → ℂ` with finite fibres, injective near every point not over a finite set `B`. -/
theorem starGraphLoops_of_capture (d : Data M) (b : Boundary M) [Nonempty (Punctured d b)]
    (F : Punctured d b → ℂ) (hFs : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ F) (hFo : IsOpenMap F)
    (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)) (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite)
    {B : Set ℂ} (hB : B.Finite) (hinj : ∀ q, F q ∉ B → ∃ U ∈ 𝓝 q, InjOn F U)
    (hcap : StarLoopsCapture F) (hsm : LiftSmoothness F) : StarGraphLoops d b F := by
  classical
  set s : Finset ℂ := insert 0 hB.toFinset
  have hBs : B ⊆ (s : Set ℂ) := fun w hw =>
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hB.mem_toFinset.mpr hw))
  obtain ⟨c₀, ⟨x₀, hx₀⟩, hc₀s, hrays⟩ :=
    exists_generic_center s hFo.isOpen_range (range_nonempty F)
  have hset : StarSetup F s c₀ :=
    { cont := hFs.continuous
      isOpenMap := hFo
      proper := hFp
      finite := hfin
      center := hc₀s
      locInj := fun q hq => hinj q fun hB' => hq (hBs hB')
      rays := hrays }
  have hFd : ∀ q, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F q := fun q =>
    (hFs q).mdifferentiableAt (by simp)
  obtain ⟨G, hV, hE, hpos, hL, r, hconn, hro, hrK, hmove⟩ :=
    hset.starGraphLoops_body hsm hFd ⟨0, Finset.mem_insert_self _ _⟩ ⟨x₀, hx₀⟩ hcap
  exact ⟨s, c₀, G, hV, hE, hpos, hL, r, hconn, hro, hrK, hmove⟩

end Graph

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **An open proper holomorphic function with finite fibres and finitely many branch values.**
The conclusions of `exists_open_proper_finite_holomorphic_doubleJ` and
`exists_open_proper_holomorphic_doubleJ_locInj` for one and the same `F`. -/
theorem exists_open_proper_finite_holomorphic_doubleJ_locInj (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ∃ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F ∧ LiftSmoothness F ∧ IsOpenMap F ∧
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) ∧ (∀ w : ℂ, (F ⁻¹' {w}).Finite) ∧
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
  have hsmooth : LiftSmoothness Fs := by
    intro c₀ c hc ℓ hℓc hℓ hinjℓ t₀
    set φ : Punctured d b → CRSurface A := fun q => toCRSurface A q.val
    have hφ : IsOpenEmbedding φ :=
      (toCRSurface A).isOpenEmbedding.comp (Punctured d b).isOpen.isOpenEmbedding_subtypeVal
    set ℓY : ℝ → CRSurface A := fun t => φ (ℓ t)
    have hℓY : Continuous ℓY := hφ.continuous.comp hℓc
    have hgl : ∀ t, F (ℓY t) = starSeg c₀ c t := fun t => hℓ t
    have hWY : φ '' univ ∈ 𝓝 (ℓY t₀) :=
      hφ.image_mem_nhds.mpr univ_mem
    have hg : ∀ᶠ y in 𝓝 (ℓY t₀), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := by
      filter_upwards [hWY] with y hy
      obtain ⟨q, -, rfl⟩ := hy
      exact hFW q.val (hSW q)
    have hne' : ¬ EventuallyConst F (𝓝 (ℓY t₀)) := by
      intro h
      apply FH.not_eventuallyConst (ℓY t₀)
      have h2 : EventuallyConst (fun y => ((F y : ℂ) : OnePoint ℂ)) (𝓝 (ℓY t₀)) :=
        h.comp _
      refine h2.congr ?_
      filter_upwards [hWY] with y hy
      obtain ⟨q, -, rfl⟩ := hy
      exact hcoe q
    have hm : localMultiplicity F (ℓY t₀) = 1 ∨ 1 ≤ t₀ := by
      rcases lt_or_ge t₀ 1 with ht | ht
      · left
        obtain ⟨U, hU, hinjU⟩ := hinjℓ t₀ ht
        refine (localMultiplicity_eq_one_iff hg).mpr ⟨φ '' U, hφ.image_mem_nhds.mpr hU, ?_⟩
        rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
        exact congrArg φ (hinjU hq hq' h)
      · exact Or.inr ht
    have hY := contMDiffAt_lift_of_localNormalForm hℓY hc hgl hg hne' hm
    have hX : ContMDiffAt 𝓘(ℝ) I₂ ∞ (Subtype.val ∘ ℓ) t₀ :=
      (contMDiff_toCRSurface_symm A (ℓY t₀)).comp t₀ hY
    exact (ContMDiffAt.subtypeVal_comp_iff _ ℓ t₀).mp hX
  refine ⟨Fs, hhol, hsmooth, ?_, ?_, ?_, ?_⟩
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
  · intro w
    have h1 : ((f : CRSurface A → OnePoint ℂ) ⁻¹' {(w : OnePoint ℂ)}).Finite :=
      FH.finite_fiber _
    refine (h1.preimage (f := fun q : Punctured d b => toCRSurface A q.val) ?_).subset ?_
    · intro x _ y _ hxy
      exact Subtype.ext ((toCRSurface A).injective hxy)
    · intro q hq
      simp only [mem_preimage, mem_singleton_iff] at hq ⊢
      rw [← hcoe q, hq]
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

/-- **P5 from the capture premise and smooth lifts.** -/
theorem p5_of_starLoopsCapture (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hcap : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      (∃ B : Set ℂ, B.Finite ∧ ∀ q, F q ∉ B → ∃ U ∈ 𝓝 q, InjOn F U) → StarLoopsCapture F)
 :
    P5 d b J := by
  obtain ⟨F, hF, hsm, hFo, hFp, hfin, B, hB, hinj⟩ :=
    exists_open_proper_finite_holomorphic_doubleJ_locInj d b J hJ
  have hG : StarGraphLoops d b F := starGraphLoops_of_capture d b F hF.1 hFo hFp hfin hB hinj
    (hcap F hF hFo hFp hfin ⟨B, hB, hinj⟩) hsm
  have hstar := p5LoopsOverStar_of_starGraphLoops d b F hG
  exact p5_of_loopsOverPoly d b J hJ hFp
    (p5LoopsOverPoly_of_null d b (p5LoopsOverNull_of_star d b hstar))
    (rungeOverPolyDense_doubleJ d b J hJ hF hfin)

/-- **The immersion from the capture premise and smooth lifts.** -/
theorem immersion_of_starLoopsCapture (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hcap : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      (∃ B : Set ℂ, B.Finite ∧ ∀ q, F q ∉ B → ∃ U ∈ 𝓝 q, InjOn F U) → StarLoopsCapture F)
 :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧
      (∀ q, Function.Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  GNP3.immersion_of_P5 d b J hJ (p5_of_starLoopsCapture d b J hJ hcap)

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.GNChain.starGraphLoops_of_capture
#print axioms PLaplaceGenus.GNIntegrate.GNChain.exists_open_proper_finite_holomorphic_doubleJ_locInj
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_starLoopsCapture
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_starLoopsCapture
