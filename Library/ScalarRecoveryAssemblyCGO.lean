import ScalarRecoveryAssemblyData
import GaussianLocalizationSurfaceFiber
import RemainderSmallMu
import RemainderSmallNu
import PhaseGoodPointsCaller
import FiberDisk
import CauchyOperatorIntegralSmoothWeights
import CauchyOperatorInverseApprox
import CauchyOperatorRightInverse
import CauchyParametrixData
import SurfaceInverseUniquenessCaller

/-!
# Scalar recovery assembly: `SurfaceCGOPhaseRegular` from the Lemma 4 side and two Lemma 12 inputs

This file assembles the per-point obligation `SurfaceCGOAt` of `SurfaceCGOPhaseRegular`
(`PhaseGoodPointsCaller.lean`) from committed pieces:

* the push-in with flow representation (`exists_pushIn_extension_of_smooth_flowRep`);
* the Lemma 4 side, as the hypothesis `PhaseAmplitudePremise` (`ScalarRecoveryAssemblyData.lean`).
  It is proved in `ScalarRecoveryAssemblyAmplitude.lean` (`phaseAmplitudePremise`), which cannot be
  imported here: `HolomorphicInterpolationBasic` and `CauchyOperatorIntegralChart` both declare
  `PLaplaceGenus.HolChartFamily.deriv_transition_ne_zero`;
* Lemma 3 data `RS`, `RT` with `RT.SmoothWeights` (`exists_parametrixData`,
  `exists_finiteRankCorrection`, `exists_finiteRankCorrectionDel_smoothWeights`), constructed;
* the conformal factors `S₁`, `S₂` on `Y'` (`exists_conformalFactor_eq_one_off`: `Sⱼ ∘ ψ = sⱼ` and
  `Sⱼ = 1` off a compact subset of `interior X`);
* Lemma 6 on `M` in slice form for both conductivities (`exists_surfaceCGO_slice`);
* `eq:small` interior (proved, from per-chart planar data) and boundary
  (`tendsto_rpow_mul_integral_faceMeasure_of_planar`, from the two open boundary estimates);
* the fiber disks (`exists_fiberDisks_of_regular`, `finite_fiber_of_regular`) and
  `nonempty_surfaceCGOAt_of_fiber`.

Residual hypotheses, stated as `Prop`s below:

* `ChartPlanarPremise hA` : per-chart planar data (`ChartPlanarData`, the hypothesis of the
  interior conclusion of Lemma 12) for the phase `(hY - c₀)^D` and datum `q a`, for some `D ≥ 3`,
  for conformal factors equal to `1` off a compact subset of `interior X`;
* `FaceRemainderPremise hA` : the two boundary estimates of Lemma 12 (`hB`: `‖B_k‖_{L¹(faces)} ≤
  c ‖r_k‖_{L¹(slices)}`, `hA`: `|k|^{2/D} ‖A_k‖_{L¹(faces)} → 0`) for the split `ρ_k = A_k + B_k`
  of the remainder read on `M`;
* `PhaseAmplitudePremise hA N` : the Lemma 4 side (phase and amplitude).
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

/-- **Residual hypothesis (Lemma 12, interior): per-chart planar data.** For a CGO surface
`ConformalOpen hA Q'`, a compact `X` covered by a finite chart family `F`, functions `hY`, `aY`
holomorphic in the charts of `F` with `(hY - c₀)^D` oscillating for all `D ≥ 1`, there is an
exponent `D ≥ 3` such that, for every conformal factor `S` (smooth in the charts, positive, and
equal to `1` off a compact subset of `interior X`, so that its Liouville potential `q` vanishes
near the frontier of `X`), the phase `(hY - c₀)^D` and the datum `q a` have per-chart planar data
with exponent `D`. (Without the last condition `ChartPlanarData.agree`, with `w` supported in
the `X`-slice, would force `q a = 0` on `frontier X`.) -/
def ChartPlanarPremise (hA : OrientedSurfaceCover c) : Prop :=
  ∀ (U' : Opens M) (Q' : OpenConformalDensity c U') (n : ℕ)
    (F : HolChartFamily (ConformalOpen hA Q') (Fin n)) (X : Set (ConformalOpen hA Q'))
    (hX : IsCompact X) (hY aY : ConformalOpen hA Q' → ℂ) (c₀ : ℂ),
    F.covers X →
    (∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target) →
    (∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target) →
    (∀ D : ℕ, 1 ≤ D → F.IsOscillatingPhase X (fun y => (hY y - c₀) ^ D)) →
    ∃ D : ℕ, 3 ≤ D ∧ ∀ S : ConformalOpen hA Q' → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target) →
      (∀ y, 0 < S y) →
      (∃ L : Set (ConformalOpen hA Q'), IsCompact L ∧ L ⊆ interior X ∧ ∀ y ∉ L, S y = 1) →
      Nonempty (∀ i, F.ChartPlanarData X (fun y => (hY y - c₀) ^ D)
        (sliceExt (sliceRestr' F hX (F.cgoPotential S) * sliceRestr' F hX (F.ofFun aY)))
        (D : ℝ) i)

/-- **Residual hypothesis (Lemma 12, boundary): the two boundary estimates.** For a Lemma 6 fixed
point `r k = K_k (a + r k)` (Lemma 3 data with smooth weights, oscillating phase, per-chart planar
data with `Dg > 7/3`) and a function `ρY` on `Y'` reading `r` on the core slices, the remainder
`ρ_k = ρY_k ∘ ψ` on `M` splits as `A_k + B_k` (paper: `A_k = K_k a`, `B_k = K_k r_k` on `ψ(∂M)`)
with
* (`hB`) `‖B_k‖_{L¹(faces)} ≤ c_B ‖r_k‖_{L¹(slices)}`, and
* (`hA`) `|k|^{2/Dg} ‖A_k‖_{L¹(faces)} → 0` (`A_k` measurable, finite face norm). -/
def FaceRemainderPremise (hA : OrientedSurfaceCover c) [MeasurableSpace M] : Prop :=
  ∀ (ψ : M → M) (U' : Opens M) (hU' : range ψ ⊆ (U' : Set M)) (Q' : OpenConformalDensity c U')
    (n : ℕ) (F : HolChartFamily (ConformalOpen hA Q') (Fin n)) (X : Set (ConformalOpen hA Q'))
    (hX : IsCompact X) (D D' : F.ParametrixData X) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel), RT.SmoothWeights →
    ∀ Φ : ConformalOpen hA Q' → ℂ, F.IsOscillatingPhase X Φ →
    ∀ (q a : F.SliceSpace X) (Dg : ℝ), 7 / 3 < Dg →
    (∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i) →
    ∀ r : ℂ → F.SliceSpace X, (∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) →
    ∀ ρY : ℂ → ConformalOpen hA Q' → ℂ,
      (∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
        ρY k ((F.chart i).symm z) = sliceExt (r k) i z) →
      ∃ (A B : ℂ → M → ℂ) (cB : ℝ), 0 ≤ cB ∧
        (∀ᶠ k in cobounded ℂ, ∀ x, ρY k (toY hA hU' x) = A k x + B k x) ∧
        (∀ᶠ k in cobounded ℂ, Measurable (A k)) ∧
        (∀ᶠ k in cobounded ℂ,
          faceL1 c (B k) ≤ ENNReal.ofReal (cB * (F.lpNormOn X 1 (sliceExt (r k))).toReal)) ∧
        (∀ᶠ k in cobounded ℂ, faceL1 c (A k) ≠ ⊤) ∧
        Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * (faceL1 c (A k)).toReal) (cobounded ℂ) (𝓝 0)

/-- **A conformal factor equal to `1` off a compact subset of `interior X`.** For `s` smooth and
positive on `M` there is `S` on `Y' = ConformalOpen hA Q'`, `C^∞` in every holomorphic chart,
positive, with `S ∘ ψ = s`, and `S = 1` off a compact `L ⊆ interior X`: `S = exp (χ G)` with `G`
a smooth extension of `log s` along `ψ` and `χ` a smooth cutoff, `1` on `ψ M`, `0` off an open
set with compact closure in `interior X`. -/
theorem exists_conformalFactor_eq_one_off [CompactSpace M] (hA : OrientedSurfaceCover c)
    {ψ : M → M} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hemb : IsClosedEmbedding ψ)
    (hrep : PushInFlowRep ψ) {U' : Opens M} (hU' : range ψ ⊆ (U' : Set M))
    (Q' : OpenConformalDensity c U') {X : Set (ConformalOpen hA Q')}
    (hψX : ∀ x, toY hA hU' x ∈ interior X) {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s)
    (hspos : ∀ x, 0 < s x) :
    ∃ S : ConformalOpen hA Q' → ℝ,
      (∀ e ∈ atlas ℂ (ConformalOpen hA Q'), ContDiffOn ℝ ∞ (fun w => S (e.symm w)) e.target) ∧
      (∀ y, 0 < S y) ∧ (∀ x, S (toY hA hU' x) = s x) ∧
      ∃ L : Set (ConformalOpen hA Q'), IsCompact L ∧ L ⊆ interior X ∧ ∀ y ∉ L, S y = 1 := by
  have hlog : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (s x)) := fun x =>
    (Real.contDiffAt_log.2 (hspos x).ne').comp_contMDiffAt (hs x)
  obtain ⟨G, hG, hGf⟩ := exists_contMDiff_extension_of_flowRep hemb hrep hlog
  have hvalemb := ConformalOpen.isOpenEmbedding_val (hA := hA) (N := Q')
  set O : Set M := ConformalOpen.val '' interior X with hOdef
  have hOo : IsOpen O := hvalemb.isOpenMap _ isOpen_interior
  have hψO : range ψ ⊆ O := by
    rintro _ ⟨x, rfl⟩
    exact ⟨toY hA hU' x, hψX x, rfl⟩
  obtain ⟨O₁, hO₁o, hψO₁, hO₁O, hO₁c⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_range hψ.continuous) hOo hψO
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 2) (n := (⊤ : ℕ∞))
    hO₁o.isClosed_compl (isCompact_range hψ.continuous).isClosed
    (disjoint_compl_left_iff_subset.2 hψO₁)
  have hχs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => χ x) := χ.contMDiff
  have hEG : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (χ x * G x)) :=
    Real.contDiff_exp.comp_contMDiff (hχs.mul hG)
  have hrange : closure O₁ ⊆ range (ConformalOpen.val : ConformalOpen hA Q' → M) := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hO₁O hx
    exact ⟨y, hy⟩
  refine ⟨fun y => Real.exp (χ y.val * G y.val), fun e he => ?_, fun y => Real.exp_pos _,
    fun x => ?_, ConformalOpen.val ⁻¹' closure O₁,
    hvalemb.isInducing.isCompact_preimage' hO₁c hrange, ?_, fun y hy => ?_⟩
  · exact ConformalOpen.contDiffOn_comp_chart_symm hA hEG he
  · show Real.exp (χ (ψ x) * G (ψ x)) = s x
    rw [hχ1 (mem_range_self x), hGf, Pi.one_apply, one_mul, Real.exp_log (hspos x)]
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hO₁O hy
    rw [← ConformalOpen.val_injective hzy]
    exact hz
  · have hy' : y.val ∈ O₁ᶜ := fun h => hy (subset_closure h)
    show Real.exp (χ y.val * G y.val) = 1
    rw [hχ0 hy', Pi.zero_apply, zero_mul, Real.exp_zero]

/-- **`SurfaceCGOAt` at a good point from a realized configuration.** -/
theorem nonempty_surfaceCGOAt_of_config [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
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
    (hfc : Continuous f) {p : M}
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
    (ha1 : ‖aY (toY hA hU' p)‖ = 1) (ha0 : ∀ x, f x = f p → x ≠ p → aY (toY hA hU' x) = 0)
    (hplanar : ChartPlanarPremise hA) (hface : FaceRemainderPremise hA) :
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
  obtain ⟨D, hD3, hdata⟩ := hplanar U' Q' n F X hX hY aY (f p) hF hhY ha hosc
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
  obtain ⟨S₁, hS₁, hS₁pos, hS₁s, hL₁⟩ :=
    exists_conformalFactor_eq_one_off hA hψ hemb hrep hU' Q' hψX hs₁ hs₁pos
  obtain ⟨S₂, hS₂, hS₂pos, hS₂s, hL₂⟩ :=
    exists_conformalFactor_eq_one_off hA hψ hemb hrep hU' Q' hψX hs₂ hs₂pos
  have hS₁' := fun j => hS₁ _ (F.chart_mem_atlas j)
  have hS₂' := fun j => hS₂ _ (F.chart_mem_atlas j)
  obtain ⟨u₁, ρ₁, ρY₁, hu₁, hρ₁, hus₁, hρs₁, heq₁, hsup₁, -, r₁, hr₁, hrel₁⟩ :=
    exists_surfaceCGO_slice hA hψ hinj hint hbij hor Nint hU' hQ' hX hF hψX RS RT hΦ ha hN hNN
      hs₁ hs₁pos hC₁ hS₁' hS₁pos hS₁s
  obtain ⟨u₂, ρ₂, ρY₂, hu₂, hρ₂, hus₂, hρs₂, heq₂, hsup₂, -, r₂, hr₂, hrel₂⟩ :=
    exists_surfaceCGO_slice hA hψ hinj hint hbij hor Nint hU' hQ' hX hF hψX RS RT hΦ ha hN hNN
      hs₂ hs₂pos hC₂ hS₂' hS₂pos hS₂s
  have data₁ := (hdata S₁ hS₁' hS₁pos hL₁).some
  have data₂ := (hdata S₂ hS₂' hS₂pos hL₂).some
  -- `eq:small`, interior
  obtain ⟨τ', hτ, hτc, hdetJ⟩ := exists_bulkReading_jacobian (F := F) (hU := hU') hψ hbij
  obtain ⟨Cc, hCc, hcmp⟩ := exists_sliceComparison_bulkMeasure g ρ hψ.continuous hinj hF hψX
    τ' hτ hτc hdetJ
  have hμ₁ := tendsto_rpow_mul_integral_of_planar hX hΦ RS RT hR _ _ hr₁ hDg data₁ hcmp hCc hρ₁
    (hρs₁.mono fun k hk => hk.continuous.measurable) hrel₁
  have hμ₂ := tendsto_rpow_mul_integral_of_planar hX hΦ RS RT hR _ _ hr₂ hDg data₂ hcmp hCc hρ₂
    (hρs₂.mono fun k hk => hk.continuous.measurable) hrel₂
  -- `eq:small`, boundary
  obtain ⟨A₁, B₁, cB₁, hcB₁, hsplit₁, hAm₁, hB₁, hAfin₁, hA₁⟩ :=
    hface ψ U' hU' Q' n F X hX PD PD RS RT hR Φ hΦ _ _ (D : ℝ) hDg data₁ r₁ hr₁ ρY₁ hrel₁
  obtain ⟨A₂, B₂, cB₂, hcB₂, hsplit₂, hAm₂, hB₂, hAfin₂, hA₂⟩ :=
    hface ψ U' hU' Q' n F X hX PD PD RS RT hR Φ hΦ _ _ (D : ℝ) hDg data₂ r₂ hr₂ ρY₂ hrel₂
  have hν₁ := tendsto_rpow_mul_integral_faceMeasure_of_planar hX hΦ RS RT hR _ _ hr₁ hDg data₁
    hA.mem_atlas N hs₁ hs₂ hs₁pos ρ (ρ := ρ₁)
    (hsplit₁.mono fun k hk x => (hρ₁ k x).trans (hk x))
    (hρs₁.mono fun k hk => hk.continuous.measurable) hAm₁ hcB₁ hB₁ hAfin₁ hA₁
  have hν₂ := tendsto_rpow_mul_integral_faceMeasure_of_planar hX hΦ RS RT hR _ _ hr₂ hDg data₂
    hA.mem_atlas N hs₁ hs₂ hs₁pos ρ (ρ := ρ₂)
    (hsplit₂.mono fun k hk x => (hρ₂ k x).trans (hk x))
    (hρs₂.mono fun k hk => hk.continuous.measurable) hAm₂ hcB₂ hB₂ hAfin₂ hA₂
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

/-- **`SurfaceCGOPhaseRegular` from the Lemma 4 side and the two Lemma 12 inputs.** -/
theorem surfaceCGOPhaseRegular_of_premises [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hreal : ∀ hA : OrientedSurfaceCover c, ((𝓡∂ 2).boundary M).Nonempty →
      ∀ N : InteriorConformalDensity c, PhaseAmplitudePremise hA N)
    (hplanar : ∀ hA : OrientedSurfaceCover c, ChartPlanarPremise hA)
    (hface : ∀ hA : OrientedSurfaceCover c, FaceRemainderPremise hA) :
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
  exact nonempty_surfaceCGOAt_of_config hA hcover g N hN hdet hs₁ hs₂ hs₁pos hs₂pos hC₁ hC₂ ρ
    hρ hψ hinj hint hbij hor hemb hrep hf hfs.continuous hfib hbdp hU' hQ' hconn hX hF hXc hψX
    hhY ha hosc hYf hac ha1 ha0 (hplanar hA) (hface hA)

include hc horient in
/-- **Conditional caller of premise B5b (DN form)**, with residual hypotheses the Lemma 4 side
(`PhaseAmplitudePremise`), per-chart planar data (`ChartPlanarPremise`) and the two boundary
estimates of Lemma 12 (`FaceRemainderPremise`). -/
theorem fixedConformalFactorPremiseDN_of_premises [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (root : ι) (hroot : (c root).center.val 0 = 0)
    (hreal : ∀ hA : OrientedSurfaceCover c, ((𝓡∂ 2).boundary M).Nonempty →
      ∀ N : InteriorConformalDensity c, PhaseAmplitudePremise hA N)
    (hplanar : ∀ hA : OrientedSurfaceCover c, ChartPlanarPremise hA)
    (hface : ∀ hA : OrientedSurfaceCover c, FaceRemainderPremise hA) :
    FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_surfaceCGOPhaseRegular hc horient root hroot
    (surfaceCGOPhaseRegular_of_premises hc horient hreal hplanar hface)

end Caller

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_conformalFactor_eq_one_off
#print axioms PLaplaceGenus.nonempty_surfaceCGOAt_of_config
#print axioms PLaplaceGenus.surfaceCGOPhaseRegular_of_premises
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_premises
