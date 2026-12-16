import HolomorphicTraceGlobalCGO

/-!
# B5a from the global CGO of surface 1 for the realization the chain chooses

`GlobalFirstCGOPremise` (`HolomorphicTraceLinkedAssembly`) quantifies over EVERY enlarged
realization `R₁` of surface 1. The CGO phase must however be holomorphic near the image of `M` in
the push-in surface `Y = ConformalOpen hA Q`; for an arbitrary `R₁` the germ `u` need not extend
there. The B5a chain (`conformalRecoveryPremiseDN_of_immersion_root`) only applies the claim (C)
to the realization it chooses itself (a smoothly immersed one, from
`smoothImmersionRealizationPremise`). Here the premise is restricted accordingly:

* `GlobalFirstCGOPremisePushIn` : for every smooth density `C₁`, SOME smoothly immersed realization
  `R₁` (the chain's choice: the push-in realization `Y = ConformalOpen hA Q₂`, `emb = toY`) for
  which the global CGO families of surface 1 exist for every germ `u` of `R₁` with nonconstant
  trace and every configuration of (C) (proved in `HolomorphicTraceGlobalAssembly`);
* `GlobalFirstPushInSettingPremise` : the same with the global push-in Lemma 6 setting
  (`GlobalFirstPushInSetting`) in place of the CGO families; it implies the former by
  `GlobalFirstPushInSetting.nonempty_globalFirstCGO` (one CGO family, read at every face point).

The B5a chain is re-run (copies of `exists_smoothTransfer_of_immersion`,
`conformalRecoveryPremiseDN_of_immersion_root`, `holomorphicTraceClaimPremise_of_cgoSegments`) so
that only the restricted premise is needed:

* `conformalRecoveryPremiseDN_of_pushInCGO` : **B5a** from `GlobalFirstCGOPremisePushIn` and
  `SecondLemma7ChartPremise`;
* `conformalRecoveryPremiseDN_of_globalPushInSetting` : **B5a** from
  `GlobalFirstPushInSettingPremise` and `SecondLemma7ChartPremise`.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

/-- The boundary trace of the germ `u` is not constant. (For a constant trace no CGO phase with
these boundary values is nonconstant, so `GlobalFirstCGO` cannot exist; the B5a chain treats this
case directly by the constant transfer.) -/
def EnlargedConformalRealization.TraceNonconst {hA : OrientedSurfaceCover c}
    {N : InteriorConformalDensity c} (R : EnlargedConformalRealization hA N)
    (u : R.F.germAlgebra R.img) : Prop :=
  ∃ b₁ ∈ (𝓡∂ 2).boundary M, ∃ b₂ ∈ (𝓡∂ 2).boundary M,
    (u : R.img → ℂ) (R.homeo b₁) ≠ (u : R.img → ℂ) (R.homeo b₂)

/-- The claim (C) of Lemma 9 for the germs of ONE realization `R₁` of surface 1 (and a fixed
surface 2): the conclusion of `HolomorphicTraceClaimPremise` at `R₁`. -/
def HolomorphicTraceClaimAt [CompactSpace M] [ConnectedSpace M] (hA : OrientedSurfaceCover c)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c)
    (R₁ : EnlargedConformalRealization hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)) :
    Prop :=
  ∀ (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
    IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
    (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
        (u : R₁.img → ℂ) (R₁.homeo b)) →
    R₁.TraceNonconst u →
    (∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      deriv (fun x' => l ((c k).coordinates.symm (stripToFace (x', 0)))) x =
        faceTangentPairing (chartHodgeStar
          (normalizedDensity (C₂.coeff k (stripToFace (x, 0))))
          (surfaceChartCovector h (c k) (stripToFace (x, 0))))) ∧
    (∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      deriv (fun x' => -h ((c k).coordinates.symm (stripToFace (x', 0)))) x =
        faceTangentPairing (chartHodgeStar
          (normalizedDensity (C₂.coeff k (stripToFace (x, 0))))
          (surfaceChartCovector l (c k) (stripToFace (x, 0)))))

/-- **Restricted residual hypothesis (global CGO of surface 1, for the chain's realization).**
For every smooth density `C₁`, some smoothly immersed realization `R₁` of surface 1 (the
push-in realization chosen by the B5a chain) such that, for every surface 2 with the same DN map
and every germ `u` of `R₁` with NONCONSTANT trace (`TraceNonconst`; for a constant trace no
`GlobalFirstCGO` can exist, and the chain uses the constant transfer instead) and harmonic
extensions `h`, `l` of its trace, the global CGO families of surface 1 for the claims for `F` and
`-iF` exist. -/
def GlobalFirstCGOPremisePushIn (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c),
      ∃ R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient), R₁.IsSmoothImmersion ∧
        ∀ (C₂ : SurfaceConductivityDensity c), C₂.IsSmooth c →
          SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
          ∀ (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
            IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
            (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
                (u : R₁.img → ℂ) (R₁.homeo b)) → R₁.TraceNonconst u →
            Nonempty (GlobalFirstCGO C₁ l h) ∧ Nonempty (GlobalFirstCGO C₁ (fun z => -h z) l)

/-- **Restricted residual hypothesis (global push-in setting of surface 1).** As
`GlobalFirstCGOPremisePushIn`, with the global Lemma 6 setting on the push-in surface
(`GlobalFirstPushInSetting`: phase `h + i l`, resp. `l - i h`, on `ConformalOpen hA Q`) in place
of the CGO families. -/
def GlobalFirstPushInSettingPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c),
      ∃ R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient), R₁.IsSmoothImmersion ∧
        ∀ (C₂ : SurfaceConductivityDensity c), C₂.IsSmooth c →
          SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
          ∀ (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
            IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
            (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
                (u : R₁.img → ℂ) (R₁.homeo b)) → R₁.TraceNonconst u →
            Nonempty (GlobalFirstPushInSetting hA C₁ h₁ l h) ∧
              Nonempty (GlobalFirstPushInSetting hA C₁ h₁ (fun z => -h z) l)

/-- The CGO form of the restricted premise from the setting form (Lemma 6 applied once). -/
theorem globalFirstCGOPremisePushIn_of_setting [CompactSpace M] [ConnectedSpace M]
    (hP : GlobalFirstPushInSettingPremise c) : GlobalFirstCGOPremisePushIn c := by
  intro hA hcover hbd C₁ h₁
  obtain ⟨R₁, hE, hR⟩ := hP hA hcover hbd C₁ h₁
  refine ⟨R₁, hE, fun C₂ h₂ hDN u h l hh hl hhh hlh htr hnc => ?_⟩
  obtain ⟨⟨P⟩, ⟨P'⟩⟩ := hR C₂ h₂ hDN u h l hh hl hhh hlh htr hnc
  exact ⟨P.nonempty_globalFirstCGO, P'.nonempty_globalFirstCGO⟩

/-- **The claim (C) at one realization** from its global CGO families and Lemma 7 for surface 2
(the proofs of `holomorphicTraceCGOSegmentPremise_of_globalCGO` and
`holomorphicTraceClaimPremise_of_cgoSegments`, at `R₁`). -/
theorem holomorphicTraceClaimAt_of_globalCGO [CompactSpace M] [ConnectedSpace M]
    (hA : OrientedSurfaceCover c) (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂)
    (R₁ : EnlargedConformalRealization hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
    (hG : ∀ (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
      IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
      (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
          (u : R₁.img → ℂ) (R₁.homeo b)) → R₁.TraceNonconst u →
      Nonempty (GlobalFirstCGO C₁ l h) ∧ Nonempty (GlobalFirstCGO C₁ (fun z => -h z) l))
    (hL7 : SecondLemma7ChartPremise c) : HolomorphicTraceClaimAt hA C₁ C₂ h₁ R₁ := by
  intro u h l hh hl hhh hlh htr hnc
  obtain ⟨⟨G⟩, ⟨G'⟩⟩ := hG u h l hh hl hhh hlh htr hnc
  refine ⟨fun k x hx => ?_, fun k x hx => ?_⟩
  · exact stripStarClaim_of_cgoSegments (hA.mem_atlas k) hl
      (fun y hy => exists_holomorphicTraceCGOSegment_of_globalCGO hA hcover hbd root hroot C₁ C₂
        h₁ h₂ hDN hh hhh G hL7 k hy) x hx
  · exact stripStarClaim_of_cgoSegments (hA.mem_atlas k) hh.neg
      (fun y hy => exists_holomorphicTraceCGOSegment_of_globalCGO hA hcover hbd root hroot C₁ C₂
        h₁ h₂ hDN hl hlh G' hL7 k hy) x hx

/-- **Smooth transfers for an immersed realization from the claim at that realization** (the
proof of `exists_smoothTransfer_of_immersion`, with (C) only at `R₁`). -/
theorem exists_smoothTransfer_of_immersion_claimAt [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (hA : OrientedSurfaceCover c) (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (R₁ : EnlargedConformalRealization hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
    (hE : R₁.IsSmoothImmersion) (hC : HolomorphicTraceClaimAt hA C₁ C₂ h₁ R₁)
    (u : R₁.F.germAlgebra R₁.img) :
    ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
      IsHolInside hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) φ ∧
      ∀ b ∈ (𝓡∂ 2).boundary M, φ b = R₁.germOnM u b := by
  -- a constant trace: the constant transfer
  by_cases hnc : R₁.TraceNonconst u
  swap
  · obtain ⟨b₀, hb₀⟩ := hbd
    refine ⟨fun _ => R₁.germOnM u b₀, contMDiff_const, fun x hx => mdifferentiableAt_const,
      fun b hb => ?_⟩
    by_contra hne
    exact hnc ⟨b₀, hb₀, b, hb, hne⟩
  have hφ := R₁.contMDiff_germOnM_of_isSmoothImmersion hE u
  have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (R₁.germOnM u x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hφ
  have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (R₁.germOnM u x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hφ
  obtain ⟨h, hh, hhh, hhb⟩ := exists_normalizedDensity_harmonic_extension hA.mem_atlas
    hA.orient hcover root hroot C₂ h₂ hre
  obtain ⟨l, hl, hlh, hlb⟩ := exists_normalizedDensity_harmonic_extension hA.mem_atlas
    hA.orient hcover root hroot C₂ h₂ him
  have htr : ∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
      (u : R₁.img → ℂ) (R₁.homeo b) := by
    intro b hb
    rw [hhb b hb, hlb b hb]
    exact Complex.re_add_im (R₁.germOnM u b)
  obtain ⟨hdh, hdl⟩ := hC u h l hh hl hhh hlh htr hnc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  refine ⟨fun x => (h x : ℂ) + (l x : ℂ) * Complex.I, ?_, ?_, htr⟩
  · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => (h x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp_contMDiff hh
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => l x • Complex.I) :=
      hl.smul contMDiff_const
    have h3 : (fun x => (h x : ℂ) + (l x : ℂ) * Complex.I) =
        fun x => (h x : ℂ) + l x • Complex.I := by
      funext x; rw [Complex.real_smul]
    rw [h3]
    exact h1.add h2
  · intro x hx
    exact holomorphicTrace_mdifferentiable_of_strip hA.mem_atlas hA.orient C₂ h₂ hA ρ hρ hh hl
      hhh hlh (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hdh hdl (ConformalInterior.mk x hx)

/-- **B5a caller from the global CGO of surface 1 for the chain's realization**
(`GlobalFirstCGOPremisePushIn`), Lemma 7 for surface 2 in chart form
(`SecondLemma7ChartPremise`), and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_pushInCGO [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hG : GlobalFirstCGOPremisePushIn c)
    (hL7 : SecondLemma7ChartPremise c) :
    ConformalRecoveryPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let hA : OrientedSurfaceCover c := OrientedSurfaceCover.of_innerSource hc horient hcover
  obtain ⟨R₁, hE₁, hG₁⟩ := hG hA hcover hbd C₁ h₁
  obtain ⟨R₂, hE₂, hG₂⟩ := hG hA hcover hbd C₂ h₂
  have hDN' : SameWeakLinearDN hA.mem_atlas hA.orient C₂ C₁ := sameWeakLinearDN_symm hDN
  exact exists_conformal_diffeomorph_of_smoothTransfers hA hbd h₁ h₂ R₁ R₂
    (R₁.exists_germ_coordinate_of_isSmoothImmersion hE₁)
    (R₂.exists_germ_coordinate_of_isSmoothImmersion hE₂)
    (exists_smoothTransfer_of_immersion_claimAt root hroot hA hcover hbd C₁ C₂ h₁ h₂ R₁ hE₁
      (holomorphicTraceClaimAt_of_globalCGO hA hcover hbd root hroot C₁ C₂ h₁ h₂ hDN R₁
        (hG₁ C₂ h₂ hDN) hL7))
    (exists_smoothTransfer_of_immersion_claimAt root hroot hA hcover hbd C₂ C₁ h₂ h₁ R₂ hE₂
      (holomorphicTraceClaimAt_of_globalCGO hA hcover hbd root hroot C₂ C₁ h₂ h₁ hDN' R₂
        (hG₂ C₁ h₁ hDN') hL7))

/-- **B5a caller from the global push-in setting of surface 1 for the chain's realization**
(`GlobalFirstPushInSettingPremise`), Lemma 7 for surface 2 in chart form, and a root chart on the
boundary. -/
theorem conformalRecoveryPremiseDN_of_globalPushInSetting [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hP : GlobalFirstPushInSettingPremise c)
    (hL7 : SecondLemma7ChartPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_pushInCGO hc horient root hroot
    (globalFirstCGOPremisePushIn_of_setting hP) hL7

end PLaplaceGenus

#print axioms PLaplaceGenus.globalFirstCGOPremisePushIn_of_setting
#print axioms PLaplaceGenus.holomorphicTraceClaimAt_of_globalCGO
#print axioms PLaplaceGenus.exists_smoothTransfer_of_immersion_claimAt
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_pushInCGO
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_globalPushInSetting
