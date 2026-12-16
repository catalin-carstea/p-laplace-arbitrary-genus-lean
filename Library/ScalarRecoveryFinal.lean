import ScalarRecoveryPlanar
import ChartPlanarCaller
import ScalarRecoveryFinalGood
import ScalarRecoveryFinalTransfer

/-!
# Premise B5b (DN form) without the per-chart planar premise

Re-assembly of `ScalarRecoveryPlanar.lean` in which the (false in general) hypothesis
`ChartPlanarPremise` is replaced by `HolChartFamily.exists_exponent_chartPlanarData`
(`ChartPlanarCaller.lean`): a compact `L₀` with `ψ M ⊆ interior L₀ ⊆ L₀ ⊆ interior X` on which the
`f p`-points of `hY` are simple and `hY'` vanishes identically near no point
(`HolChartFamily.exists_good_compact`, `good_range_toY`) gives one exponent `D ≥ 3`, and the two
conformal factors are built equal to `1` off compact subsets of `interior L₀`.
-/

open Set Filter Function Metric TopologicalSpace Topology Bornology Complex Matrix MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

open SurfacePushIn HolChartFamily HolChartFamily.ParametrixData ConformalFactorExtension

/-- **`SurfaceCGOAt` at a good point from a realized configuration**, with the boundary smallness
supplied by `tendsto_rpow_mul_integral_faceMeasure_cgo'` and the per-chart planar data by
`exists_exponent_chartPlanarData` on a compact neighbourhood `L₀` of `ψ M` with simple
`f p`-points (copy of the proof of `nonempty_surfaceCGOAt_of_config_planar` without
`ChartPlanarPremise`; `f` locally constant at no interior point is the extra input). -/
theorem nonempty_surfaceCGOAt_of_config_unconditional [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M]
    (hA : OrientedSurfaceCover c) (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    (hdet : ∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).det = 1)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate fun i => (c i).source)
    {ψ : M → M} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) (hemb : IsClosedEmbedding ψ)
    (hrep : PushInFlowRep ψ)
    {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ConformalInterior hA
      (N.toInteriorConformalDensity hN hA.mem_atlas hA.orient) => f x.val))
    (hfc : Continuous f) (hloc : ∀ p ∈ (𝓡∂ 2).interior M, ¬ ∀ᶠ q in 𝓝 p, f q = f p) {p : M}
    (hfib : ∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
      ∀ φ ∈ atlas ℂ (ConformalInterior hA (N.toInteriorConformalDensity hN hA.mem_atlas hA.orient)),
        ConformalInterior.mk q hq ∈ φ.source →
        deriv ((fun y : ConformalInterior hA
          (N.toInteriorConformalDensity hN hA.mem_atlas hA.orient) => f y.val) ∘ φ.symm)
          (φ (ConformalInterior.mk q hq)) ≠ 0)
    (hbd : f p ∉ f '' (𝓡∂ 2).boundary M)
    {U' : Opens M} (hU' : range ψ ⊆ (U' : Set M)) {Q' : OpenConformalDensity c U'}
    (hQ' : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q'.coeff i q = (pushDensity hA hψ hinj hint hbij hor
        (N.toInteriorConformalDensity hN hA.mem_atlas hA.orient)).coeff i q)
    (hconn : ConnectedSpace (ConformalOpen hA Q'))
    {X : Set (ConformalOpen hA Q')} {n : ℕ} {F : HolChartFamily (ConformalOpen hA Q') (Fin n)}
    (hX : IsCompact X) (hF : F.covers X) (hXc : (Xᶜ).Nonempty)
    (hψX : ∀ x, toY hA hU' x ∈ interior X)
    {hY aY : ConformalOpen hA Q' → ℂ}
    (hhY : ∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target)
    (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    (hosc : ∀ D : ℕ, 1 ≤ D → F.IsOscillatingPhase X (fun y => (hY y - f p) ^ D))
    (hYf : ∀ x, hY (toY hA hU' x) = f x) (hac : Continuous fun x => aY (toY hA hU' x))
    (ha1 : ‖aY (toY hA hU' p)‖ = 1) (ha0 : ∀ x, f x = f p → x ≠ p → aY (toY hA hU' x) = 0) :
    Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
      (potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p) := by
  set Nint := N.toInteriorConformalDensity hN hA.mem_atlas hA.orient with hNint
  -- the CGO surface is σ-compact
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  have := U'.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace (ConformalOpen hA Q') := inferInstanceAs (SigmaCompactSpace U')
  -- the exponent
  have : LocallyCompactSpace (ConformalOpen hA Q') :=
    ChartedSpace.locallyCompactSpace ℂ (ConformalOpen hA Q')
  have hKc : IsCompact (range (toY hA hU' (Q := Q'))) :=
    isCompact_range (continuous_toY hA hψ hU')
  obtain ⟨L₀, hL₀, hKL₀, hL₀X, hsimple, hnc⟩ := HolChartFamily.exists_good_compact (X := X) hhY
    hKc (by rintro _ ⟨x, rfl⟩; exact hψX x)
    (good_range_toY hA hψ hinj hint hbij hor Nint hU' hQ' F hhY hYf hloc hfib hbd)
  have hψL₀ : ∀ x, toY hA hU' x ∈ interior L₀ := fun x => hKL₀ ⟨x, rfl⟩
  obtain ⟨D, hD3, hdata⟩ :=
    HolChartFamily.exists_exponent_chartPlanarData hX hL₀ hL₀X hhY hsimple hnc
  have hD1 : 1 ≤ D := by omega
  have hD2 : 2 ≤ D := by omega
  set Φ : ConformalOpen hA Q' → ℂ := fun y => (hY y - f p) ^ D with hΦdef
  have hΦ : F.IsOscillatingPhase X Φ := hosc D hD1
  have hDg : (7 : ℝ) / 3 < (D : ℝ) := by
    have : (3 : ℝ) ≤ D := by exact_mod_cast hD3
    linarith
  -- Lemma 3 data
  obtain ⟨PD⟩ := F.exists_parametrixData hX hF
  obtain ⟨RS⟩ := PD.exists_finiteRankCorrection hX (F.dbarDenseOn hX hXc hF)
  obtain ⟨RT, hR⟩ := PD.exists_finiteRankCorrectionDel_smoothWeights hX (F.delDenseOn hX hXc hF)
  have hNN := toInteriorConformalDensity_coeff_eq_of_det_one hA.mem_atlas hA.orient hN hdet
  -- the two CGO families (slice form)
  obtain ⟨S₁, hS₁, hS₁pos, hS₁s, L₁, hL₁c, hL₁, hL₁1⟩ :=
    exists_conformalFactor_eq_one_off hA hψ hemb hrep hU' Q' hψL₀ hs₁ hs₁pos
  obtain ⟨S₂, hS₂, hS₂pos, hS₂s, L₂, hL₂c, hL₂, hL₂1⟩ :=
    exists_conformalFactor_eq_one_off hA hψ hemb hrep hU' Q' hψL₀ hs₂ hs₂pos
  have hS₁' := fun j => hS₁ _ (F.chart_mem_atlas j)
  have hS₂' := fun j => hS₂ _ (F.chart_mem_atlas j)
  obtain ⟨u₁, ρ₁, ρY₁, hu₁, hρ₁, hus₁, hρs₁, heq₁, hsup₁, -, r₁, hr₁, hrel₁⟩ :=
    exists_surfaceCGO_slice hA hψ hinj hint hbij hor Nint hU' hQ' hX hF hψX RS RT hΦ ha hN hNN
      hs₁ hs₁pos hC₁ hS₁' hS₁pos hS₁s
  obtain ⟨u₂, ρ₂, ρY₂, hu₂, hρ₂, hus₂, hρs₂, heq₂, hsup₂, -, r₂, hr₂, hrel₂⟩ :=
    exists_surfaceCGO_slice hA hψ hinj hint hbij hor Nint hU' hQ' hX hF hψX RS RT hΦ ha hN hNN
      hs₂ hs₂pos hC₂ hS₂' hS₂pos hS₂s
  have data₁ := (hdata S₁ aY hS₁' hS₁pos ha L₁ hL₁c
    (hL₁.trans interior_subset) hL₁1).some
  have data₂ := (hdata S₂ aY hS₂' hS₂pos ha L₂ hL₂c
    (hL₂.trans interior_subset) hL₂1).some
  -- `eq:small`, interior
  obtain ⟨τ', hτ, hτc, hdetJ⟩ := exists_bulkReading_jacobian (F := F) (hU := hU') hψ hbij
  obtain ⟨Cc, hCc, hcmp⟩ := exists_sliceComparison_bulkMeasure g ρ hψ.continuous hinj hF hψX
    τ' hτ hτc hdetJ
  have hμ₁ := tendsto_rpow_mul_integral_of_planar hX hΦ RS RT hR _ _ hr₁ hDg data₁ hcmp hCc hρ₁
    (hρs₁.mono fun k hk => hk.continuous.measurable) hrel₁
  have hμ₂ := tendsto_rpow_mul_integral_of_planar hX hΦ RS RT hR _ _ hr₂ hDg data₂ hcmp hCc hρ₂
    (hρs₂.mono fun k hk => hk.continuous.measurable) hrel₂
  -- `eq:small`, boundary (unconditional, `RemainderBoundaryFinal.lean`)
  have hν₁ := tendsto_rpow_mul_integral_faceMeasure_cgo' hψ hinj hbij hF hψX hX hΦ RS RT hR _ _
    hr₁ hDg data₁ N hs₁ hs₂ hs₁pos ρ hρ₁ hrel₁ hρs₁
  have hν₂ := tendsto_rpow_mul_integral_faceMeasure_cgo' hψ hinj hbij hF hψX hX hΦ RS RT hR _ _
    hr₂ hDg data₂ N hs₁ hs₂ hs₁pos ρ hρ₂ hrel₂ hρs₂
  -- the solution fields
  obtain ⟨R, v₁, w₁, v₂, w₂, r₁', r₂', hr₁', hr₂', sv₁, sw₁, sv₂, sw₂, dv₁, dw₁, dv₂, dw₂,
      hprod⟩ :=
    surfaceCGO_pair_fields hA.mem_atlas hs₁ hs₂ hs₁pos hs₂pos (fun x => Φ (toY hA hU' x))
      (fun x => aY (toY hA hU' x)) hu₁ hu₂ hus₁ hus₂ heq₁ heq₂
  have e₁ : r₁' = ρ₁ := funext fun k => funext (hr₁' k)
  have e₂ : r₂' = fun k => ρ₂ (-k) := funext fun k => funext (hr₂' k)
  subst e₁ e₂
  have hFeq : (fun x => Φ (toY hA hU' x)) = fun z => (f z - f p) ^ D :=
    funext fun x => by simp only [hΦdef, hYf]
  rw [hFeq] at hprod
  -- fiber disks
  obtain ⟨d, hd⟩ := exists_fiberDisks_of_regular hA Nint g ρ hρ hf hfib hbd D
  have hFc : Continuous fun z => (f z - f p) ^ D := (hfc.sub continuous_const).pow D
  have hFf : ∀ z, (fun z => (f z - f p) ^ D) z = 0 ↔ f z = f p := fun z => by
    simp only [pow_eq_zero_iff (by omega : D ≠ 0), sub_eq_zero]
  refine nonempty_surfaceCGOAt_of_fiber hA.mem_atlas hA.orient hcover g N hN hs₁ hs₂ hs₁pos
    hs₂pos ρ hbd hFc hac hFf hD2 sv₁ sw₁ sv₂ sw₂ dv₁ dw₁ dv₂ dw₂ hprod ?_ ?_ hμ₁
    (tendsto_rpow_mul_integral_neg hμ₂) hν₁ (tendsto_rpow_mul_integral_neg hν₂) d
    (fun x hx _ => hd x hx) ha1 ha0
  · filter_upwards [hρs₁, tendsto_neg_cobounded.eventually hρs₂] with k hk1 hk2
    exact ⟨hk1, hk2⟩
  · intro ε hε
    filter_upwards [hsup₁ ε hε, tendsto_neg_cobounded.eventually (hsup₂ ε hε)] with k hk1 hk2 z
    exact ⟨hk1 z, hk2 z⟩


section Caller

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **`SurfaceCGOPhaseRegular` from the Lemma 4 side.** -/
theorem surfaceCGOPhaseRegular_unconditional [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hreal : ∀ hA : OrientedSurfaceCover c, ((𝓡∂ 2).boundary M).Nonempty →
      ∀ N : InteriorConformalDensity c, PhaseAmplitudePremise hA N) :
    SurfaceCGOPhaseRegular hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  set hA := OrientedSurfaceCover.of_innerSource hc horient hcover with hAdef
  obtain ⟨ρ, hρ, -⟩ := hDN
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  have hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source := fun x _ => by
    have : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    exact ⟨k, (c k).innerSource_subset_source hk⟩
  obtain ⟨ψ, hψ, hinj, hint, hbij, hor, hrep, hemb, -, -, hintr, -, -, -, -, -, -, -, U, hU, Q,
      hQ⟩ := exists_pushIn_extension_of_smooth_flowRep hA hcov N hN
  obtain ⟨f, hf, hfs, hloc, hgood⟩ :=
    hreal hA hbd _ ψ hψ hinj hint hbij hor hemb hintr U hU Q hQ
  refine ⟨ρ, hρ, g, f, hf, hfs, hloc, fun p hp hfib hbdp => ?_⟩
  have hfin := finite_fiber_of_regular hA _ g ρ hρ hfs.continuous hf hfib hbdp
  obtain ⟨U', hU', Q', hQ', hconn, X, n, F, hX, hF, hXc, hψX, hY, aY, hhY, ha, hosc, hYf, hac,
      ha1, ha0⟩ := hgood p hp hfin hbdp
  exact nonempty_surfaceCGOAt_of_config_unconditional hA hcover g N hN hdet hs₁ hs₂ hs₁pos
    hs₂pos hC₁ hC₂ ρ hρ hψ hinj hint hbij hor hemb hrep hf hfs.continuous hloc hfib hbdp hU' hQ'
    hconn hX hF hXc
    hψX hhY ha hosc hYf hac ha1 ha0

include hc horient in
/-- **Premise B5b (DN form)**, with the Lemma 4 side discharged by `phaseAmplitudePremise` and
the per-chart planar data by `exists_exponent_chartPlanarData`; no residual hypothesis. -/
theorem fixedConformalFactorPremiseDN_unconditional [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (root : ι) (hroot : (c root).center.val 0 = 0) :
    FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_surfaceCGOPhaseRegular hc horient root hroot
    (surfaceCGOPhaseRegular_unconditional hc horient
      (fun hA hbd N => phaseAmplitudePremise hA hbd N))

end Caller

end PLaplaceGenus

#print axioms PLaplaceGenus.nonempty_surfaceCGOAt_of_config_unconditional
#print axioms PLaplaceGenus.surfaceCGOPhaseRegular_unconditional
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_unconditional
