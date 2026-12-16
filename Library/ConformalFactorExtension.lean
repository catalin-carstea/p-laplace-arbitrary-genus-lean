import ConformalFactorExtensionLocal

/-!
# The smooth positive conformal factor `S` on `Y` (premise of `exists_surfaceCGO`)

* `IsothermalOpenChartData.contDiffAt_map_symm` : the inverse of an isothermal coordinate is
  `C^∞` on the image of its ball (inverse function theorem; the structure only records `C¹`).
* `ConformalOpen.contDiffOn_comp_chart_symm` : a function smooth on `M` (boundary included),
  restricted to `Y = ConformalOpen hA Q`, is `C^∞` in every holomorphic chart of `Y`.
* `SurfacePushIn.exists_conformalFactor` : for `s` smooth and positive on `M` there is `S` on `Y`,
  `C^∞` in every atlas chart, positive, with `S ∘ ψ = s`; namely `S = exp G` with `G` a smooth
  extension of `log s` along `ψ` (`exists_contMDiff_extension_of_flowRep`).
* `SurfacePushIn.exists_pushIn_biholomorphism_extension_flowRep` : the push-in extension theorem,
  with the flow representation of `ψ` exported.
* `SurfacePushIn.exists_surfaceCGO_of_flowRep` : Lemma 6 on `M` with the premise `S` discharged.
-/

open Set Filter Function Metric TopologicalSpace Topology Bornology Complex Matrix
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace IsothermalOpenChartData

variable {U : Opens M} {N : OpenConformalDensity c U} (D : IsothermalOpenChartData N)

/-- The inverse of an isothermal coordinate is `C^∞` on the image of its ball. -/
theorem contDiffAt_map_symm {w : ℂ} (hw : D.map.symm w ∈ ball D.center D.radius) :
    ContDiffAt ℝ ∞ D.map.symm w := by
  set z := D.map.symm w with hz
  have hcg : ContDiffAt ℝ ∞ D.map z := D.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hw)
  obtain ⟨hP, -⟩ := D.isothermal z hw
  have hD : LinearMap.det ((fderiv ℝ D.map z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hP.ne'
  let L : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD).toContinuousLinearEquiv
  have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ D.map z := rfl
  have hd : HasFDerivAt (D.map.toOpenPartialHomeomorph : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ)
      (D.map.toOpenPartialHomeomorph.symm w) := by
    have h1 := (hcg.differentiableAt (by simp)).hasFDerivAt
    rw [← hL] at h1
    exact h1
  have := D.map.toOpenPartialHomeomorph.contDiffAt_symm (n := ∞) (mem_univ _) hd
    (by simpa using hcg)
  simpa using this

end IsothermalOpenChartData

namespace ConformalOpen

/-- **Smooth functions on `M` are smooth in the holomorphic charts of `Y`.** -/
theorem contDiffOn_comp_chart_symm (hA : OrientedSurfaceCover c) {U : Opens M}
    {Q : OpenConformalDensity c U} {G : M → ℝ} (hG : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G)
    {e : OpenPartialHomeomorph (ConformalOpen hA Q) ℂ} (he : e ∈ atlas ℂ (ConformalOpen hA Q)) :
    ContDiffOn ℝ ∞ (fun w => G (e.symm w).val) e.target := by
  obtain ⟨D, hne, rfl⟩ := he
  set Ψ := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx) with hΨ
  intro w hw
  have hwΨ : w ∈ Ψ.target := Ψ.subtypeRestr_target_subset hne hw
  have hev : (fun w => G ((isothermalChart hA Q D hne).symm w).val) =ᶠ[𝓝 w]
      fun w => G ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm w))) := by
    filter_upwards [(isothermalChart hA Q D hne).open_target.mem_nhds hw] with v hv
    exact congrArg G (Ψ.subtypeRestr_symm_apply hne hv)
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
  have hball : D.map.symm w ∈ ball D.center D.radius := hwΨ
  obtain ⟨x, hx, hxy, -⟩ := D.exists_of_mem_target hwΨ
  have h1 : ContDiffAt ℝ ∞ (fun q => G ((c D.idx).coordinates.symm q))
      (chartComplexIso.symm (D.map.symm w)) := by
    rw [← hxy]
    exact contDiffAt_comp_coordinates_symm (hA.mem_atlas D.idx) hG
      ((c D.idx).source_subset hx.1) (Q.subset_interior hx.2)
  have h2 : ContDiffAt ℝ ∞ (fun w => chartComplexIso.symm (D.map.symm w)) w :=
    chartComplexIso.symm.contDiff.contDiffAt.comp w (D.contDiffAt_map_symm hball)
  exact ContDiffAt.comp (g := fun q => G ((c D.idx).coordinates.symm q)) w h1 h2

end ConformalOpen

namespace SurfacePushIn

open ConformalFactorExtension

/-- **The conformal factor on `Y`.** For `s` smooth and positive on `M`, there is a positive `S`
on `Y = ConformalOpen hA Q`, `C^∞` in every holomorphic chart, with `S ∘ ψ = s`. -/
theorem exists_conformalFactor [CompactSpace M] (hA : OrientedSurfaceCover c) {ψ : M → M}
    (hemb : IsClosedEmbedding ψ) (hrep : PushInFlowRep ψ) {U : Opens M}
    (hU : range ψ ⊆ (U : Set M)) (Q : OpenConformalDensity c U) {s : M → ℝ}
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x) :
    ∃ S : ConformalOpen hA Q → ℝ,
      (∀ e ∈ atlas ℂ (ConformalOpen hA Q), ContDiffOn ℝ ∞ (fun w => S (e.symm w)) e.target) ∧
      (∀ y, 0 < S y) ∧ ∀ x, S (toY hA hU x) = s x := by
  have hlog : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (s x)) := fun x =>
    (Real.contDiffAt_log.2 (hspos x).ne').comp_contMDiffAt (hs x)
  obtain ⟨G, hG, hGf⟩ := exists_contMDiff_extension_of_flowRep hemb hrep hlog
  have hEG : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (G x)) :=
    Real.contDiff_exp.comp_contMDiff hG
  refine ⟨fun y => Real.exp (G y.val), fun e he => ?_, fun y => Real.exp_pos _, fun x => ?_⟩
  · exact ConformalOpen.contDiffOn_comp_chart_symm hA hEG he
  · show Real.exp (G (ψ x)) = s x
    rw [hGf, Real.exp_log (hspos x)]


/-- **Push-in biholomorphism with an extended density, and the flow representation of `ψ`.**
`exists_pushIn_biholomorphism_extension` with `PushInFlowRep ψ` exported (same proof). -/
theorem exists_pushIn_biholomorphism_extension_flowRep [CompactSpace M]
    (hA : OrientedSurfaceCover c)
    (hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source)
    (N : InteriorConformalDensity c)
    (hNs : ∀ k a b, ContDiffOn ℝ ∞ (fun q => N.coeff k q a b) (c k).coordinateClosure)
    (hNp : ∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).PosDef) :
    ∃ (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
      (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
      (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
      (hor : SurfaceOrientationPreserving c ψ),
      PushInFlowRep ψ ∧
      IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧
      ((pushOpens ψ hψ hbij : TopologicalSpace.Opens M) : Set M) = ψ '' (𝓡∂ 2).interior M ∧
      interior (range ψ) = ψ '' (𝓡∂ 2).interior M ∧
      frontier (range ψ) = ψ '' (𝓡∂ 2).boundary M ∧
      (∀ x, (pushMap hA hψ hinj hint hbij hor N x).val = ψ x.val) ∧
      Bijective (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) ∧
      LeftInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      RightInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      ∃ U : Opens M, range ψ ⊆ (U : Set M) ∧ ∃ Q : OpenConformalDensity c U,
        ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
          Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := by
  obtain ⟨ψ, hψ, hinj, hint, hbij, τ, hτ, Fl, hFlψ, hFl0, hFlint, hloc⟩ :=
    SurfaceInwardCollar.exists_inward_flow_embedding (M := M)
  obtain ⟨h1, h2, -, -, -, -⟩ := pushIn_topology hψ hinj hint hbij
  obtain ⟨h7, h8⟩ := interior_frontier_range hψ hinj hint hbij hτ hFlψ hloc
  have hor := orientationPreserving_of_flow hA hτ hFlψ hFl0 hFlint hloc
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := pushMap_biholomorphic hA hψ hinj hint hbij hor N
  set P := pushDensity hA hψ hinj hint hbij hor N
  have hext : ∀ y ∈ range ψ, LocalDensityExtension c P y := by
    rintro _ ⟨p, rfl⟩
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hp | hp
    · exact localDensityExtension_of_mem P ⟨p, hp, rfl⟩
    · obtain ⟨k, hk⟩ := hcov p hp
      exact localDensityExtension_of_flow hA hNs hNp hψ hinj hint hbij hor h1.isEmbedding hτ hFlψ
        hp hk (hloc p)
  obtain ⟨U, hU, Q, hQ⟩ := exists_extension_of_local hA P h2 hext
  refine ⟨ψ, hψ, hinj, hint, hbij, hor, ⟨τ, hτ, Fl, hFlψ, hloc⟩, h1, h2, rfl, h7, h8, b1, b2, b3,
    b4, b5, b6, U, hU, Q, fun i q hq => hQ i q ?_⟩
  refine image_mono (fun x hx => ?_) hq
  obtain ⟨hxs, z, hz, rfl⟩ := hx
  exact ⟨hxs, hU ⟨z, rfl⟩, z, hz, rfl⟩

/-- **The smooth-conductivity case, with the flow representation of `ψ`.** -/
theorem exists_pushIn_extension_of_smooth_flowRep [CompactSpace M] (hA : OrientedSurfaceCover c)
    (hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) :
    let N := C.toInteriorConformalDensity hC hA.mem_atlas hA.orient
    ∃ (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
      (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
      (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
      (hor : SurfaceOrientationPreserving c ψ),
      PushInFlowRep ψ ∧
      IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧
      ((pushOpens ψ hψ hbij : TopologicalSpace.Opens M) : Set M) = ψ '' (𝓡∂ 2).interior M ∧
      interior (range ψ) = ψ '' (𝓡∂ 2).interior M ∧
      frontier (range ψ) = ψ '' (𝓡∂ 2).boundary M ∧
      (∀ x, (pushMap hA hψ hinj hint hbij hor N x).val = ψ x.val) ∧
      Bijective (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) ∧
      LeftInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      RightInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      ∃ U : Opens M, range ψ ⊆ (U : Set M) ∧ ∃ Q : OpenConformalDensity c U,
        ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
          Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := by
  intro N
  exact exists_pushIn_biholomorphism_extension_flowRep hA hcov N
    (fun k a b => hC.normalized_contDiffOn k a b) (fun k q hq => (C.splitting k hq).2.2.1)

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} [Fintype ι'] {F : HolChartFamily (ConformalOpen hA Q) ι'}
  {X : Set (ConformalOpen hA Q)}

open HolChartFamily HolChartFamily.ParametrixData in
/-- **Lemma 6 on `M`, with the conformal factor `S` constructed.** `exists_surfaceCGO` with the
premise (`S` smooth positive on `Y` with `S ∘ ψ = s`) discharged by `exists_conformalFactor`,
for a push-in `ψ` with its flow representation (as produced by
`exists_pushIn_extension_of_smooth_flowRep`). -/
theorem exists_surfaceCGO_of_flowRep [CompactSpace M]
    (hemb : IsClosedEmbedding ψ) (hrep : PushInFlowRep ψ)
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (hX : IsCompact X) (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {D D' : F.ParametrixData X} (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {aY : ConformalOpen hA Q → ℂ} (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple Ns s) :
    ∃ (u ρ : ℂ → M → ℂ) (ρY : ℂ → ConformalOpen hA Q → ℂ),
      (∀ k x, u k x = cexp (k * Φ (toY hA hU x)) * (aY (toY hA hU x) + ρ k x)) ∧
      (∀ k x, ρ k x = ρY k (toY hA hU x)) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u k)) ∧
      (∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ρ k)) ∧
      (∀ᶠ k in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
        chartDivergence (fun x => C.coeff i x *ᵥ
          surfaceChartCovector (fun y => (u k y).re / s y) (c i) x) q = 0 ∧
        chartDivergence (fun x => C.coeff i x *ᵥ
          surfaceChartCovector (fun y => (u k y).im / s y) (c i) x) q = 0) ∧
      (∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ x, ‖ρ k x‖ ≤ ε) ∧
      (∀ j (K : Set ℂ), IsCompact K → K ⊆ F.interiorSlice X j → ∀ ε > 0,
        ∀ᶠ k in cobounded ℂ, ∀ z ∈ K,
          ‖fderiv ℝ (fun w => ρY k ((F.chart j).symm w)) z‖ ≤ ε * ‖k‖) := by
  obtain ⟨S, hS, hSpos, hSs⟩ := exists_conformalFactor hA hemb hrep hU Q hs hspos
  exact exists_surfaceCGO hA hψ hinj hint hbij hor N hU hQ hX hF hψX RS RT hΦ ha hNs hNN hs hspos
    hC (fun j => hS _ (F.chart_mem_atlas j)) hSpos hSs

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.ConformalFactorExtension.exists_contMDiff_extension_of_flowRep
#print axioms PLaplaceGenus.IsothermalOpenChartData.contDiffAt_map_symm
#print axioms PLaplaceGenus.ConformalOpen.contDiffOn_comp_chart_symm
#print axioms PLaplaceGenus.SurfacePushIn.exists_conformalFactor
#print axioms PLaplaceGenus.SurfacePushIn.exists_pushIn_biholomorphism_extension_flowRep
#print axioms PLaplaceGenus.SurfacePushIn.exists_pushIn_extension_of_smooth_flowRep
#print axioms PLaplaceGenus.SurfacePushIn.exists_surfaceCGO_of_flowRep
