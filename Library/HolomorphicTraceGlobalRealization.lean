import HolomorphicTraceGlobalSetting

/-!
# The restricted premise for the push-in realization chosen by the B5a chain

`GlobalFirstPushInPhasePremise` (`HolomorphicTraceGlobalSetting`) asks, for every smooth density,
for SOME smoothly immersed realization together with an oscillating phase on a push-in surface
for each germ with nonconstant trace. Here the realization is the push-in realization of
`smoothImmersionRealizationPremise` (`Y = ConformalOpen hA Q₂`, `emb = toY`, the construction
repeated verbatim, now with the flow-representation push-in), and the phase is read off the germ
itself: its representative `f` is holomorphic on an open `V ⊇ toY M` of the push-in surface.
What is left is a statement about one holomorphic function on the push-in surface:

* `PushInGermPhasePremise` : a function `f` holomorphic on an open `V ⊇ toY M` of the (connected)
  push-in surface, with `f ∘ toY` nonconstant on `∂M`, agrees on `toY M` with an oscillating phase
  for some compact `X ⊇ toY M` (in its interior, `Xᶜ ≠ ∅`) and chart cover `F` of `X`.

* `globalFirstPushInPhasePremise_of_germ` : `GlobalFirstPushInPhasePremise` from it;
* `conformalRecoveryPremiseDN_of_pushInGermPhase` : **B5a** from `PushInGermPhasePremise` and
  `SecondLemma7ChartPremise`.
-/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function TopologicalSpace Complex
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

open SurfacePushIn ConformalFactorExtension in
/-- **Residual hypothesis (the germ as a phase on the push-in surface).** For a push-in `ψ` (with
flow representation) and `Q` extending the pushed density of `C₁`, with `ConformalOpen hA Q`
connected: every `f` holomorphic on an open `V ⊇ toY M` with `f ∘ toY` nonconstant on `∂M`
agrees on `toY M` with an oscillating phase `Φ` for some compact `X` (containing `toY M` in its
interior, with nonempty complement) and some finite chart cover `F` of `X`. -/
def PushInGermPhasePremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c)
    {ψ : M → M} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ), Topology.IsClosedEmbedding ψ → PushInFlowRep ψ →
    ∀ {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U},
      (∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
        Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)).coeff i q) →
      ConnectedSpace (ConformalOpen hA Q) →
      ∀ (f : ConformalOpen hA Q → ℂ) (V : Set (ConformalOpen hA Q)), IsOpen V →
        range (toY hA hU) ⊆ V → (∀ y ∈ V, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) →
        (∃ b₁ ∈ (𝓡∂ 2).boundary M, ∃ b₂ ∈ (𝓡∂ 2).boundary M,
          f (toY hA hU b₁) ≠ f (toY hA hU b₂)) →
        ∃ (ι' : Type) (_ : Fintype ι') (F : HolChartFamily (ConformalOpen hA Q) ι')
          (X : Set (ConformalOpen hA Q)),
          IsCompact X ∧ F.covers X ∧ (Xᶜ).Nonempty ∧ (∀ x, toY hA hU x ∈ interior X) ∧
          ∃ Φ : ConformalOpen hA Q → ℂ, F.IsOscillatingPhase X Φ ∧
            ∀ x, Φ (toY hA hU x) = f (toY hA hU x)

open EnlargedRealization EnlargedConformalRealization in
/-- **`GlobalFirstPushInPhasePremise` from `PushInGermPhasePremise`**, for the push-in realization
(the construction of `smoothImmersionRealizationPremise`, repeated verbatim with the
flow-representation push-in; the phase is the representative of the germ). -/
theorem globalFirstPushInPhasePremise_of_germ [CompactSpace M] [ConnectedSpace M]
    (hG : PushInGermPhasePremise c) : GlobalFirstPushInPhasePremise c := by
  intro hA hcover hbd C hC
  have hbd' := hbd
  set N := C.toInteriorConformalDensity hC hA.mem_atlas hA.orient with hNdef
  have hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source := fun x _ => by
    have : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    exact ⟨k, (c k).innerSource_subset_source hk⟩
  obtain ⟨ψ, hψ, hinj, hint, hbij, hor, hrep, hemb, hcpt, -, h7, -, -, -, -, -, -, -, U, hU, Q,
    hQ⟩ := SurfacePushIn.exists_pushIn_extension_of_smooth_flowRep hA hcov C hC
  obtain ⟨b, hb⟩ := hbd
  have := locallyConnectedSpace (M := M)
  have hrc : IsPreconnected (range ψ) := isPreconnected_range hψ.continuous
  -- the connected open set `U₂ ⊇ range ψ`
  set W2 := connectedComponentIn (U : Set M) (ψ b) with hW2def
  have hW2o : IsOpen W2 := U.isOpen.connectedComponentIn
  have hψW2 : range ψ ⊆ W2 := hrc.subset_connectedComponentIn (mem_range_self b) hU
  have hW2U : W2 ⊆ U := connectedComponentIn_subset _ _
  have hW2c : IsConnected W2 := isConnected_connectedComponentIn_iff.2 (hU (mem_range_self b))
  obtain ⟨V, hVo, hψV, hVW2, hVc⟩ := exists_open_between_and_isCompact_closure hcpt hW2o hψW2
  -- the connected open set `Ω ⊇ range ψ` with compact closure in `U₂`
  set W := connectedComponentIn V (ψ b) with hWdef
  have hWo : IsOpen W := hVo.connectedComponentIn
  have hψW : range ψ ⊆ W := hrc.subset_connectedComponentIn (mem_range_self b) hψV
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hclW : closure W ⊆ W2 := (closure_mono hWV).trans hVW2
  have hclWc : IsCompact (closure W) := hVc.of_isClosed_subset isClosed_closure (closure_mono hWV)
  let U2 : Opens M := ⟨W2, hW2o⟩
  let Q2 : OpenConformalDensity c U2 := restrictDensity Q hW2U
  have hU2 : range ψ ⊆ (U2 : Set M) := hψW2
  have hQ2 : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q2.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := hQ
  let emb : M → ConformalOpen hA Q2 := SurfacePushIn.toY hA hU2
  have hembc : Continuous emb := Continuous.subtype_mk hψ.continuous _
  have hembi : Injective emb := fun x y h => hinj (congrArg ConformalOpen.val h)
  have hvalemb := ConformalOpen.isOpenEmbedding_val (hA := hA) (N := Q2)
  have hvalrange : range (ConformalOpen.val : ConformalOpen hA Q2 → M) = W2 := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.val_mem, fun hx => ⟨ConformalOpen.mk x hx, rfl⟩⟩
  set K : Set (ConformalOpen hA Q2) := ConformalOpen.val ⁻¹' closure W with hKdef
  set Ω : Set (ConformalOpen hA Q2) := ConformalOpen.val ⁻¹' W with hΩdef
  have hK : IsCompact K := hvalemb.isInducing.isCompact_preimage' hclWc (hvalrange ▸ hclW)
  obtain ⟨s, F0, hF0⟩ := HolChartFamily.exists_covers hK
  let F : HolChartFamily (ConformalOpen hA Q2) (Fin s.card) :=
    { chart := fun i => F0.chart (s.equivFin.symm i)
      chart_mem_atlas := fun i => F0.chart_mem_atlas _
      core := fun i => F0.core (s.equivFin.symm i)
      isCompact_core := fun i => F0.isCompact_core _
      core_subset_target := fun i => F0.core_subset_target _ }
  have hF : F.covers K := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF0 hy)
    refine mem_iUnion.2 ⟨s.equivFin j, ?_⟩
    show y ∈ (F0.chart (s.equivFin.symm (s.equivFin j))).symm ''
      interior (F0.core (s.equivFin.symm (s.equivFin j)))
    rw [Equiv.symm_apply_apply]
    exact hj
  -- interior of the image
  have hint_iff : ∀ x, x ∈ (𝓡∂ 2).interior M ↔ emb x ∈ interior (range emb) := by
    intro x
    constructor
    · intro hx
      exact SurfacePushIn.toY_mem_interior_range hA hψ hbij hU2 hx
    · intro hx
      have h1 : ConformalOpen.val (emb x) ∈ interior (ConformalOpen.val '' range emb) :=
        hvalemb.isOpenMap.image_interior_subset _ ⟨_, hx, rfl⟩
      have h2 : ConformalOpen.val '' range emb = range ψ := by
        rw [← range_comp]
        rfl
      rw [h2, h7] at h1
      obtain ⟨z, hz, hzx⟩ := h1
      exact hinj hzx ▸ hz
  have hintEq : interior (range emb) = emb '' (𝓡∂ 2).interior M := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := interior_subset hy
      exact ⟨x, (hint_iff x).2 hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hint_iff x).1 hx
  have hpre : IsPreconnected (interior (range emb)) := by
    rw [hintEq]
    exact isPreconnected_interior.image _ hembc.continuousOn
  have hcl : range emb ⊆ closure (interior (range emb)) := by
    rintro _ ⟨x, rfl⟩
    rw [hintEq]
    refine image_closure_subset_closure_image hembc ⟨x, ?_, rfl⟩
    rw [closure_interior_eq_univ]
    trivial
  have hbint : b ∉ (𝓡∂ 2).interior M := fun h =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := M)).ne_of_mem h hb rfl
  have hS : F.GermSetting K Ω (range emb) :=
    { hK := hK
      hKc := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
        have hsub : W2 ⊆ closure W := fun x hx => by
          have : ConformalOpen.mk (hA := hA) (N := Q2) x hx ∈ K := hne ▸ mem_univ _
          exact this
        have heq : closure W = W2 := subset_antisymm hclW hsub
        have hclo : IsClopen W2 := ⟨heq ▸ isClosed_closure, hW2o⟩
        have huniv := hclo.eq_univ ⟨ψ b, hψW2 (mem_range_self b)⟩
        exact hbint (Q.subset_interior (hW2U (huniv ▸ mem_univ b)))
      hF := hF
      hΩ := hWo.preimage hvalemb.continuous
      hΩK := interior_maximal (preimage_mono subset_closure) (hWo.preimage hvalemb.continuous)
      hΩc := by
        rw [← hvalemb.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset (hvalrange ▸ (subset_closure.trans hclW))]
        exact hWc
      hMc := isCompact_range hembc
      hMconn := isPreconnected_range hembc
      hMΩ := by
        rintro _ ⟨x, rfl⟩
        exact hψW (mem_range_self x)
      hM := by
        by_contra hne
        have hsub : W ⊆ range ψ := by
          intro w hw
          by_contra hwr
          refine hne ⟨ConformalOpen.mk w (subset_closure.trans hclW hw), hw, ?_⟩
          rintro ⟨z, hz⟩
          exact hwr ⟨z, congrArg ConformalOpen.val hz⟩
        have heq : range ψ = W := subset_antisymm hψW hsub
        have hclo : IsClopen (range ψ) := ⟨hcpt.isClosed, heq ▸ hWo⟩
        have huniv := hclo.eq_univ ⟨ψ b, mem_range_self b⟩
        obtain ⟨z, hz⟩ := (huniv ▸ mem_univ b : b ∈ range ψ)
        exact hbint (hz ▸ hint z) }
  have hhol : ∀ (x : M) (hx : x ∈ (𝓡∂ 2).interior M) (f : ConformalOpen hA Q2 → ℂ),
      F.HolAt f (emb x) ↔
        MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f (emb y.val))
          (ConformalInterior.mk x hx) := by
    intro x hx f
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hS.exists_source (mem_range_self x)
      exact SurfacePushIn.pullback_mdifferentiableAt hA hψ hinj hint hbij hor N hU2 hQ2 f _
        (h.mdifferentiableAt hj)
    · intro h
      exact holAt_of_mdifferentiableAt F
        (SurfacePushIn.mdifferentiableAt_of_pullback hA hψ hinj hint hbij hor N hU2 hQ2 f _ h)
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  have := U2.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hsig : SigmaCompactSpace (ConformalOpen hA Q2) := inferInstanceAs (SigmaCompactSpace U2)
  have hconn : ConnectedSpace (ConformalOpen hA Q2) := isConnected_iff_connectedSpace.1 hW2c
  refine ⟨{ Y := ConformalOpen hA Q2
            instSigma := hsig
            instConnected := hconn
            κ := Fin s.card
            F := F
            K := K
            Ω := Ω
            emb := emb
            isEmbedding := (hembc.isClosedEmbedding hembi).isEmbedding
            setting := hS
            mem_interior_iff := hint_iff
            isPreconnected_interior := hpre
            subset_closure_interior := hcl
            holAt_iff := hhol }, ?_, ?_⟩
  swap
  · -- the claim data for the germs of this realization
    intro C₂ h₂ hDN u h l hh hl hhh hlh htr hnc
    obtain ⟨f, V', hV', hMV', hf, hu⟩ := u.2
    set V : Set (ConformalOpen hA Q2) := V' ∩ ⋃ j, (F.chart j).source with hVdef
    have hVo : IsOpen V := hV'.inter (isOpen_iUnion fun j => (F.chart j).open_source)
    have hMV : range emb ⊆ V := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨j, hj⟩ := hS.exists_source (mem_range_self x)
      exact ⟨hMV' (mem_range_self x), mem_iUnion.2 ⟨j, hj⟩⟩
    have hfV : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y := by
      intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
      exact (hf y hy.1).mdifferentiableAt hj
    have hfb : ∀ b ∈ (𝓡∂ 2).boundary M,
        f (emb b) = (h b : ℂ) + (l b : ℂ) * Complex.I := by
      intro b hb
      rw [htr b hb]
      exact (hu ⟨emb b, mem_range_self b⟩).symm
    have hnc' : ∃ b₁ ∈ (𝓡∂ 2).boundary M, ∃ b₂ ∈ (𝓡∂ 2).boundary M,
        f (emb b₁) ≠ f (emb b₂) := by
      obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := hnc
      refine ⟨b₁, hb₁, b₂, hb₂, fun heq => hne ?_⟩
      rw [hu, hu]
      exact heq
    obtain ⟨ι', _, F', X, hX, hF', hXc, hψX, Φ, hΦ, hΦf⟩ :=
      hG hA hbd' C hC hψ hinj hint hbij hor hemb hrep hU2 hQ2 hconn f V hVo hMV hfV hnc'
    refine ⟨ψ, hψ, hinj, hint, hbij, hor, hemb, hrep, U2, hU2, Q2, hQ2, hconn, ι', inferInstance,
      F', X, hX, hF', hXc, hψX, Φ, hΦ, fun b hb => ?_⟩
    rw [hΦf, hfb b hb, mul_comm Complex.I]
  intro y
  obtain ⟨j, hj⟩ := hS.exists_source (mem_range_self y)
  obtain ⟨D, hne, hD⟩ := (ConformalOpen.mem_atlas_iff hA Q2 (F.chart j)).1 (F.chart_mem_atlas j)
  have hyD : ψ y ∈ D.chartSource := by
    have h : emb y ∈ (ConformalOpen.isothermalChart hA Q2 D hne).source := hD ▸ hj
    rw [ConformalOpen.isothermalChart_source] at h
    exact h
  have hfun : (F.chart j ∘ emb) =
      fun x => D.map (chartComplexIso ((c D.idx).coordinates (ψ x))) := by
    funext x
    simp only [Function.comp_apply]
    rw [hD]
    rfl
  obtain ⟨hsm, hinv⟩ := isothermal_comp_immersion hA D hψ hbij hyD
  refine ⟨j, hj, hfun ▸ hsm, ?_⟩
  rw [hfun]
  exact exists_hasFDerivWithinAt_of_mfderiv (hsm.mdifferentiableAt (by simp)) hinv

/-- **B5a caller from the germ phase on the push-in surface** (`PushInGermPhasePremise`), Lemma 7
for surface 2 in chart form (`SecondLemma7ChartPremise`), and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_pushInGermPhase [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hG : PushInGermPhasePremise c)
    (hL7 : SecondLemma7ChartPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_globalPushInPhase hc horient root hroot
    (globalFirstPushInPhasePremise_of_germ hG) hL7

end PLaplaceGenus

#print axioms PLaplaceGenus.globalFirstPushInPhasePremise_of_germ
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_pushInGermPhase
