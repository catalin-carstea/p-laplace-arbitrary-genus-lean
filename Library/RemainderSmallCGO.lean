import SurfaceCGO

/-!
# Lemma 6 on `M`, with the slice reading of the remainder

`exists_surfaceCGO_slice` repeats the construction of `SurfacePushIn.exists_surfaceCGO`
(`SurfaceCGO.lean`, same proof) and additionally exports the Lemma 6 fixed point
`r k = K_k (a + r k)` on the slice space together with the identity
`ρY k ∘ (chart i)⁻¹ = sliceExt (r k) i` on the core slices. These are the inputs of the interior
conclusion of Lemma 12 (`tendsto_lpNormOn_remainder_div_sq_of_planar`) and of the transfer
`tendsto_rpow_mul_integral_of_sliceComparison` (`RemainderSmallInterior.lean`).
-/

open Set Filter Function Complex Metric Bornology TopologicalSpace Matrix
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace SurfacePushIn


variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}


variable {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'} {X : Set (ConformalOpen hA Q)}
  [Fintype ι']

open HolChartFamily HolChartFamily.ParametrixData in
/-- **Lemma 6 on `M` (CGO solutions on the surface with boundary).**

Data: the push-in `ψ : M → M°` with an open conformal density `Q` on `U ⊇ ψ M` extending the
pushed density of `N` (so `Y = ConformalOpen hA Q` is an open Riemann surface containing `ψ M`), a
finite holomorphic chart family `F` of `Y` covering a compact `X` with `ψ M ⊆ interior X`, the
finite-rank corrections `RS`, `RT` of Lemma 6, an oscillating holomorphic phase `Φ` and a
holomorphic amplitude `aY` on `Y`; a smooth conductivity `C = s² Ns` on `M` with `Ns = N` on the
open half balls; and a smooth positive `S` on `Y` extending `s` along `ψ` (`S ∘ ψ = s`).

The potential on `Y` is the Liouville potential `Qc = ∂ ∂̄ S / S` of `S` (`cgoPotential`), a smooth
real `(1,1)`-form; along `ψ` it is the potential `chartPotential Ns s` of `M`.

Conclusion: functions `u_k, ρ_k : M → ℂ` with
* `u_k = e^{kΦ∘ψ} (a∘ψ + ρ_k)` on `M`;
* for `|k|` large, `u_k` and `ρ_k` are `C^∞` on `M`, boundary included;
* for `|k|` large, `re u_k / s` and `im u_k / s` solve `div (C_i ∇ ·) = 0` in every surface chart;
* `sup_M |ρ_k| → 0`;
* `ρ_k = ρY_k ∘ ψ` with `|k|⁻¹ ‖d ρY_k‖ → 0` uniformly on compact sets of chart coordinates over
  `interior X ⊇ ψ M`. -/
theorem exists_surfaceCGO_slice
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (hX : IsCompact X) (hF : F.covers X) (hψX : ∀ x, toY hA hU x ∈ interior X)
    {D D' : F.ParametrixData X} (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {aY : ConformalOpen hA Q → ℂ} (ha : ∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target)
    {Ns : SurfaceConductivityDensity c} (hNs : Ns.IsSmooth c)
    (hNN : ∀ k, ∀ q ∈ (c k).domain, N.coeff k q = Ns.coeff k q)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple Ns s)
    {S : ConformalOpen hA Q → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    (hSpos : ∀ y, 0 < S y) (hSs : ∀ x, S (toY hA hU x) = s x) :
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
          ‖fderiv ℝ (fun w => ρY k ((F.chart j).symm w)) z‖ ≤ ε * ‖k‖) ∧
      ∃ r : ℂ → F.SliceSpace X,
        (∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT (sliceRestr' F hX (F.cgoPotential S)) k
          (sliceRestr' F hX (F.ofFun aY) + r k)) ∧
        (∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
          ρY k ((F.chart i).symm z) = sliceExt (r k) i z) := by
  obtain ⟨r, hr, hr0, hb, hsm, heq, hgrad⟩ := exponentialSolutions_smooth hX hF hΦ RS RT
    (cgoPotential_mem hS) (contDiffOn_cgoPotential hS hSpos) (F.ofFun_mem aY) ha
  set uY : ℂ → ConformalOpen hA Q → ℂ :=
    fun k => F.cgoGlue (expSol hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k)) with huY
  set ρY : ℂ → ConformalOpen hA Q → ℂ :=
    fun k => F.cgoGlue (expRem hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k)) with hρY
  have hsol := fun k => expSol_mem hX Φ RS RT (F.cgoPotential S) aY k (r k)
  have hrem := fun k => expRem_mem hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k)
  -- every point of `ψ M` lies in a chart, over `interior X`
  have hcov : ∀ x : M, ∃ j, toY hA hU x ∈ (F.chart j).source ∧
      F.chart j (toY hA hU x) ∈ F.interiorSlice X j := by
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF (interior_subset (hψX x)))
    have hxs : toY hA hU x ∈ (F.chart j).source := F.coreSet_subset_source j hj
    refine ⟨j, hxs, (F.chart j).map_source hxs, ?_⟩
    rw [mem_preimage, (F.chart j).left_inv hxs]
    exact hψX x
  -- smoothness of `u_k` along `ψ`
  have hsmu : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => uY k (toY hA hU x)) := by
    filter_upwards [hsm] with k hk
    exact contMDiff_cgoGlue_toY hA hψ hU hF hψX (hsol k)
      (fun j => contDiffOn_expSol (n := ⊤) hΦ ha hk j)
  refine ⟨fun k x => uY k (toY hA hU x), fun k x => ρY k (toY hA hU x), ρY, ?_, fun _ _ => rfl,
    hsmu, ?_, ?_, ?_, ?_, r, hr, ?_⟩
  · -- the representation
    intro k x
    obtain ⟨j, hxs, -⟩ := hcov x
    simp only [huY, hρY, cgoGlue_apply (hsol k) hxs, cgoGlue_apply (hrem k) hxs, expSol,
      phaseChart, ofFun, (F.chart j).left_inv hxs]
  · filter_upwards [hsm] with k hk
    exact contMDiff_cgoGlue_toY hA hψ hU hF hψX (hrem k) hk
  · -- the equations
    filter_upwards [hsm, heq, hsmu] with k hk hke hku
    intro i q hq
    have hq' := hq
    rw [← SetLike.mem_coe, ← (c i).coordinates_image_source_interior (hA.mem_atlas i)] at hq'
    obtain ⟨x, ⟨hxs, hxint⟩, rfl⟩ := hq'
    obtain ⟨Di, rfl, hxD⟩ := exists_isothermalChartData N (hA.mem_atlas i) hxs hxint
    set xI : ConformalInterior hA N := ConformalInterior.mk x hxint
    have hne : Nonempty (surfaceInteriorOpens M) := ⟨⟨x, hxint⟩⟩
    obtain ⟨j, hys, hp⟩ := hcov x
    have hy : embedY hA N hU xI ∈ (F.chart j).source := hys
    have hpt : F.chart j (embedY hA N hU xI) ∈ (F.chart j).target := (F.chart j).map_source hy
    have hpX : (F.chart j).symm (F.chart j (embedY hA N hU xI)) ∈ interior X := hp.2
    -- the solution
    have hev := cgoGlue_comp_symm_eventuallyEq (hsol k) hpt
    have hUc : ContDiffAt ℝ 2 (uY k ∘ (F.chart j).symm) (F.chart j (embedY hA N hU xI)) :=
      ((((contDiffOn_expSol (n := ⊤) hΦ ha hk j).contDiffAt
        ((F.isOpen_interiorSlice X j).mem_nhds hp)).of_le (by simp))).congr_of_eventuallyEq hev
    have hUeq : dz (dzbar (uY k ∘ (F.chart j).symm)) (F.chart j (embedY hA N hU xI)) =
        (F.cgoPotential S) j (F.chart j (embedY hA N hU xI)) *
          (uY k ∘ (F.chart j).symm) (F.chart j (embedY hA N hU xI)) := by
      have hev' : uY k ∘ (F.chart j).symm =ᶠ[𝓝 (F.chart j (embedY hA N hU xI))]
          expSol hX Φ RS RT (F.cgoPotential S) (F.ofFun aY) k (r k) j := hev
      rw [dz_congr (hev'.eventuallyEq_nhds.mono fun w hw => dzbar_congr hw),
        hke j _ hpt hpX]
      exact congrArg _ (cgoGlue_symm (hsol k) hpt).symm
    have hQr : (F.cgoPotential S j (F.chart j (embedY hA N hU xI))).im = 0 := cgoPotential_im hS hpt
    obtain ⟨ha1, ha2⟩ := chartDivergence_pullback_of_dz_dzbar_eq hA hψ hinj hint hbij hor N hU hQ
      (uY k) hku Di hne (x := xI) hxD (F.chart_mem_atlas j) hy hUc hUeq hQr
    -- the scale
    have hSm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun y => ((S (toY hA hU y) : ℝ) : ℂ)) := by
      have : (fun y => ((S (toY hA hU y) : ℝ) : ℂ)) = fun y => ((s y : ℝ) : ℂ) :=
        funext fun y => by rw [hSs]
      rw [this]
      exact Complex.ofRealCLM.contDiff.comp_contMDiff hs
    have hSc : ContDiffAt ℝ 2 ((fun y => ((S y : ℝ) : ℂ)) ∘ (F.chart j).symm)
        (F.chart j (embedY hA N hU xI)) :=
      ((contDiffOn_cgoReading hS j).contDiffAt ((F.chart j).open_target.mem_nhds hpt)).of_le
        (by simp)
    have hSeq : dz (dzbar ((fun y => ((S y : ℝ) : ℂ)) ∘ (F.chart j).symm))
        (F.chart j (embedY hA N hU xI)) = (F.cgoPotential S) j (F.chart j (embedY hA N hU xI)) *
          ((fun y => ((S y : ℝ) : ℂ)) ∘ (F.chart j).symm) (F.chart j (embedY hA N hU xI)) :=
      dz_dzbar_cgoReading hSpos j _
    obtain ⟨hb1, -⟩ := chartDivergence_pullback_of_dz_dzbar_eq hA hψ hinj hint hbij hor N hU hQ
      (fun y => ((S y : ℝ) : ℂ)) hSm Di hne (x := xI) hxD (F.chart_mem_atlas j) hy hSc hSeq hQr
    have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (uY k (toY hA hU y)).re) :=
      Complex.reCLM.contDiff.comp_contMDiff hku
    have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => (uY k (toY hA hU y)).im) :=
      Complex.imCLM.contDiff.comp_contMDiff hku
    exact ⟨chartDivergence_conformalQuotient hA.mem_atlas Ns hNs hs hre hspos hC hq
        (chartDivergence_chartPotential_of_common hA.mem_atlas hNN hs hspos
          (S' := fun y => S (toY hA hU y)) hSs hre hq hb1 ha1),
      chartDivergence_conformalQuotient hA.mem_atlas Ns hNs hs him hspos hC hq
        (chartDivergence_chartPotential_of_common hA.mem_atlas hNN hs hspos
          (S' := fun y => S (toY hA hU y)) hSs him hq hb1 ha2)⟩
  · -- the sup bound
    intro ε hε
    filter_upwards [hb, hr0.eventually (Iio_mem_nhds hε)] with k hk hkε x
    obtain ⟨j, hxs, hp⟩ := hcov x
    show ‖ρY k (toY hA hU x)‖ ≤ ε
    simp only [hρY]
    rw [cgoGlue_apply (hrem k) hxs]
    refine (hk j _ hp.1 (interior_subset hp.2)).trans (le_of_lt hkε)
  · -- the gradient bound
    intro j K hK hKX ε hε
    filter_upwards [hgrad j K hK hKX ε hε] with k hk z hz
    rw [(cgoGlue_comp_symm_eventuallyEq (hrem k) (hKX hz).1).fderiv_eq]
    exact hk z hz
  · -- the slice reading of `ρY` is the fixed point
    filter_upwards [hr] with k hk i z hz
    simp only [hρY]
    rw [cgoGlue_symm (hrem k) (F.coreSlice_subset_target X i hz), sliceExt_of_mem _ hz]
    exact expRem_eq_of_mem hΦ (fun j => (contDiffOn_cgoPotential hS hSpos j).continuousOn)
      (fun j => (ha j).continuousOn) hk hz

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.exists_surfaceCGO_slice
