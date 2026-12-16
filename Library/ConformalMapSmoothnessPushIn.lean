import ConformalMapSmoothnessRealization
import EnlargedRealization

/-!
# The push-in realization is a smooth immersion up to the boundary

The enlarged-surface realization of `enlargedRealizationPremise'` (`EnlargedRealization`) embeds
`M` in the open Riemann surface `Y = ConformalOpen hA Q₂` through the push-in `ψ : M → M°`,
which is smooth with bijective differential everywhere. Its charts are isothermal charts
`x ↦ D.map (chartComplexIso (coordinates x))` with `D.map` of positive Jacobian. Hence every
chart reads the embedding as a smooth map with invertible differential: the realization is a
smooth immersion (`IsSmoothImmersion`). This proves premise (R^i), so that B5a rests on the
claim (C) of Lemma 9 alone (with a root chart on the boundary).

* `isothermal_comp_immersion` : isothermal chart ∘ push-in is smooth with invertible `mfderiv`.
* `exists_hasFDerivWithinAt_of_mfderiv` : invertible `mfderiv` gives the chart-level derivative
  used by `contMDiffAt_of_localCoordinate`.
* `smoothImmersionRealizationPremise` : **(R^i), proved.**
* `conformalRecoveryPremiseDN_of_claim_root` : **B5a from (C)** and a root chart on the boundary.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- A bijective continuous linear map between finite-dimensional spaces is invertible. -/
theorem isInvertible_of_bijective_fd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E →L[ℝ] F} (hf : Bijective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv, by ext; rfl⟩

/-- A real-linear map of `ℂ` with positive Jacobian determinant is invertible. -/
theorem isInvertible_of_complexRealJacobian_det_pos {D : ℂ →L[ℝ] ℂ}
    (hD : 0 < (complexRealJacobian D).det) : D.IsInvertible := by
  have hdet : LinearMap.det D.toLinearMap ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hD.ne'
  refine isInvertible_of_bijective_fd ?_
  exact (LinearMap.equivOfDetNeZero D.toLinearMap hdet).bijective

/-- **Chart derivatives from `mfderiv`.** A map differentiable at `y` with invertible `mfderiv`
has an invertible derivative within the half-space in the chart at `y`. -/
theorem exists_hasFDerivWithinAt_of_mfderiv {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 2) M'] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ℓ : M' → F} {y : M'} (hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) ℓ y)
    (hinv : (mfderiv (𝓡∂ 2) 𝓘(ℝ, F) ℓ y).IsInvertible) :
    ∃ A : E₂ ≃L[ℝ] F, HasFDerivWithinAt (ℓ ∘ (extChartAt (𝓡∂ 2) y).symm) (A : E₂ →L[ℝ] F)
      (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y) := by
  obtain ⟨A, hA⟩ := hinv
  let A' : E₂ ≃L[ℝ] F := A
  refine ⟨A', ?_⟩
  have e : (A' : E₂ →L[ℝ] F) = mfderiv (𝓡∂ 2) 𝓘(ℝ, F) ℓ y := hA
  rw [e]
  have h := hd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp] at h
  exact h

variable {M : Type*} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] in
/-- **Isothermal charts read the push-in as a smooth immersion.** For an isothermal chart `D` of
an open conformal density and a smooth `ψ : M → M` with bijective differential, the map
`x ↦ D.map (chartComplexIso (coordinates (ψ x)))` is smooth at every `y` with `ψ y` in the
chart source, with invertible differential there. -/
theorem isothermal_comp_immersion (hA : OrientedSurfaceCover c) {U : Opens M}
    {Q : OpenConformalDensity c U} (D : IsothermalOpenChartData Q) {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    {y : M} (hy : ψ y ∈ D.chartSource) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
        (fun x => D.map (chartComplexIso ((c D.idx).coordinates (ψ x)))) y ∧
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ)
        (fun x => D.map (chartComplexIso ((c D.idx).coordinates (ψ x)))) y).IsInvertible := by
  set p := ψ y with hp
  have hsrc : p ∈ (c D.idx).chart.source := (c D.idx).source_subset hy.1.1
  have hmax : (c D.idx).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    IsManifold.subset_maximalAtlas (hA.mem_atlas D.idx)
  have hmax1 : (c D.idx).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hmax
  have hcoord : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E₂) ∞ ((c D.idx).coordinates) p :=
    (c D.idx).chart.contMDiffAt_extend hmax hsrc
  set z := (c D.idx).coordinates p with hzdef
  have hz : chartComplexIso z ∈ Metric.ball D.center D.radius := hy.2
  have hmap : ContDiffAt ℝ ∞ D.map (chartComplexIso z) :=
    D.contDiffOn_map.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hm : ContDiffAt ℝ ∞ (D.map ∘ chartComplexIso) z :=
    hmap.comp z chartComplexIso.contDiff.contDiffAt
  have hcp : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E₂) ∞ ((c D.idx).coordinates ∘ ψ) y :=
    hcoord.comp y (hψ y)
  have hsm := ContDiffAt.comp_contMDiffAt (I := 𝓡∂ 2) (g := D.map ∘ chartComplexIso)
    (f := (c D.idx).coordinates ∘ ψ) (x := y) hm hcp
  refine ⟨hsm, ?_⟩
  -- the differential
  have hψd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) ψ y (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ y) :=
    ((hψ y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E₂) ((c D.idx).coordinates) p
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, E₂) ((c D.idx).coordinates) p) :=
    (hcoord.mdifferentiableAt (by simp)).hasMFDerivAt
  have hmapd : HasFDerivAt D.map (fderiv ℝ D.map (chartComplexIso z)) (chartComplexIso z) :=
    (hmap.differentiableAt (by simp)).hasFDerivAt
  have hisod : HasFDerivAt (chartComplexIso : E₂ → ℂ)
      ((chartComplexIso.toContinuousLinearEquiv : E₂ ≃L[ℝ] ℂ) : E₂ →L[ℝ] ℂ) z :=
    chartComplexIso.toContinuousLinearEquiv.hasFDerivAt
  have hmd := hmapd.comp z hisod
  have hall := hmd.hasMFDerivAt.comp y (hcd.comp y hψd)
  have hfun : (fun x => D.map (chartComplexIso ((c D.idx).coordinates (ψ x)))) =
      ((D.map ∘ chartComplexIso) ∘ ((c D.idx).coordinates ∘ ψ)) := rfl
  rw [hfun, hall.mfderiv]
  refine ContinuousLinearMap.IsInvertible.comp ?_ ?_
  · refine ContinuousLinearMap.IsInvertible.comp ?_ ⟨chartComplexIso.toContinuousLinearEquiv, rfl⟩
    exact isInvertible_of_complexRealJacobian_det_pos (D.isothermal _ hz).1
  · refine ContinuousLinearMap.IsInvertible.comp ?_ ?_
    · exact isInvertible_mfderiv_extend hmax1 hsrc
    · exact isInvertible_of_bijective_fd (E := E₂) (F := E₂) (hbij y)

open EnlargedRealization EnlargedConformalRealization in
/-- **Premise (R^i), proved.** The push-in realization of `enlargedRealizationPremise'` is a
smooth immersion up to the boundary. The construction is that of `enlargedRealizationPremise'`
(`EnlargedRealization`), repeated verbatim; only the final property differs. -/
theorem smoothImmersionRealizationPremise [Fintype ι] [CompactSpace M] [ConnectedSpace M] :
    SmoothImmersionRealizationPremise c := by
  intro hA hcover hbd C hC
  set N := C.toInteriorConformalDensity hC hA.mem_atlas hA.orient with hNdef
  have hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source := fun x _ => by
    have : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    exact ⟨k, (c k).innerSource_subset_source hk⟩
  obtain ⟨ψ, hψ, hinj, hint, hbij, hor, -, hcpt, -, h7, -, -, -, -, -, -, -, U, hU, Q, hQ⟩ :=
    SurfacePushIn.exists_pushIn_extension_of_smooth hA hcov C hC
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
            holAt_iff := hhol }, ?_⟩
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

/-- **B5a from the claim (C) of Lemma 9 alone**, for a chart family with a chart centered on the
boundary: premises (R), (S), (D) and smooth boundary data are all discharged. -/
theorem conformalRecoveryPremiseDN_of_claim_root [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hC : HolomorphicTraceClaimPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_immersion_root hc horient root hroot
    smoothImmersionRealizationPremise hC

end PLaplaceGenus

#print axioms PLaplaceGenus.isInvertible_of_complexRealJacobian_det_pos
#print axioms PLaplaceGenus.exists_hasFDerivWithinAt_of_mfderiv
#print axioms PLaplaceGenus.isothermal_comp_immersion
#print axioms PLaplaceGenus.smoothImmersionRealizationPremise
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_claim_root
