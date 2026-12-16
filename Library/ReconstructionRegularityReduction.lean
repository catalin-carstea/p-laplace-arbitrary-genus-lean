import ReconstructionSmoothBackground
import SurfaceWeakPChartBeltrami
import SurfaceMinimizerCovectorResponse
import SurfaceContinuousTracePointwiseEquality
import SurfaceJetsFromSmooth
import BoundaryMeasureIdentityGreen
import SurfaceDirichletSmooth

/-!
# Reconstruction, task 2: splitting the background regularity premise

`ReconstructionSmoothBackground` records the smooth part of the manuscript's
Proposition `prop:reg` as one surface premise, `ReconstructionSmoothBackgroundPremise`.
This module splits it along the manuscript's proof (`inbox/p_Laplace_arbitrary_genus.tex`,
lines 590–675) into two strictly smaller inputs and proves the original premise from them.

* `ReconstructionGradientHolderPremise` (**general regularity, local team**). The manuscript
  sentence: "The structural bounds above are the hypotheses of the interior and boundary
  gradient estimates of Tolksdorf and Lieberman [Theorem 1]. Applying these estimates for the
  given smooth trace on a finite covering of `M` gives `u ∈ C^{1,β}(M)`." In typed form: the
  chart covector of a `C¹` representative of the weak solution is Hölder on every closed chart
  core. No noncriticality is assumed.
* `ReconstructionNoncriticalChartBootstrapPremise` (**application-specific, ours, not yet
  proved**). The manuscript paragraph "We give the additional regularity argument on a patch
  where `du` does not vanish … This proves smoothness wherever `du ≠ 0`." In typed form, a
  purely planar statement on one flat half ball (or interior ball): a function that is
  `C^{1,β}` up to the flat face with nonvanishing gradient, which solves the weighted planar
  `p`-flux equation weakly against compactly supported tests and has smooth values on the
  flat face, is smooth within the closed half plane at the centre.

The surface-to-chart reduction is proved here (`reconstructionSmoothBackgroundPremise_of_split`):

* localization of the actual surface weak equation to every open chart patch
  (`surfacePChartFlux_weak_divergence_zero`), with the classical gradient of the `C¹` reading
  identified with the weak gradient (`weakSection_closedChartCovectors`) and with the chart
  covector on the open half ball (`rrDifferentiableAt_and_chartDifferential_eq`, the `C¹`
  version of `fderiv_coordinateWeight_eq_surfaceChartDifferential`);
* the smooth boundary values: the trace of `u` is the trace of a smooth section of a smooth
  surface function `f`, so `F = f` on the whole boundary
  (`continuousSurface_eqOn_boundary_of_sameTrace`), and `f` has smooth chart readings;
* smoothness of the weight and metric readings and noncriticality of the chart covector on the
  closed patch (`surfaceChartCovector_ne_zero_at`);
* the chart criterion for smoothness on the bordered surface (`contMDiff_of_chartReadings`).
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti Metric
open scoped Manifold ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

/-- The open patch of radius `r` at `q₀` in the open half plane `{0 < q 0}`. For a boundary
centre this is the open flat half ball; for an interior centre with `r ≤ q₀ 0` it is a ball. -/
def rrPatch (q₀ : ChartPlane) (r : ℝ) : Set ChartPlane := ball q₀ r ∩ {q | 0 < q 0}

/-- The closed patch of radius `r` at `q₀` in the closed half plane `{0 ≤ q 0}`. -/
def rrClosedPatch (q₀ : ChartPlane) (r : ℝ) : Set ChartPlane := closedBall q₀ r ∩ {q | 0 ≤ q 0}

theorem isOpen_rrPatch (q₀ : ChartPlane) (r : ℝ) : IsOpen (rrPatch q₀ r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))

theorem rrPatch_subset_rrClosedPatch (q₀ : ChartPlane) (r : ℝ) :
    rrPatch q₀ r ⊆ rrClosedPatch q₀ r :=
  fun q hq => ⟨ball_subset_closedBall hq.1, show 0 ≤ q 0 from le_of_lt hq.2⟩

/-- **Noncritical chart bootstrap premise** (application-specific, ours; not yet proved).
Manuscript, proof of `prop:reg`, from "We give the additional regularity argument on a patch
where `du` does not vanish" to "This proves smoothness wherever `du ≠ 0`": difference quotients
`v_h` in the interior directions and in the direction tangential to the flat face satisfy
`∂ᵢ(B_hⁱʲ ∂ⱼ v_h + F_hⁱ) = 0` with coefficients bounded in `C^{0,β}` uniformly in `h`;
interior and boundary Schauder estimates for divergence-form equations bound `v_h` in
`C^{1,β'}`; the limit gives the second derivatives involving the tangential direction; the flux
component `P₂(q, ∂u)` is `C^{1,β'}` and the implicit function theorem gives `∂₂u`; the
classical equation is then bootstrapped by Schauder estimates.

Typed form, on one closed patch `K = closedBall q₀ r ∩ {0 ≤ q 0}` with open part
`O = ball q₀ r ∩ {0 < q 0}`: the metric `G` and weight `s > 0` are smooth on `K`, `G` is
positive definite there, `u` is continuous on `K` and differentiable on `O` with gradient `v`,
`v` is `β`-Hölder and nowhere zero on `K`, `u` agrees on the flat face with a function `ψ`
smooth on `K`, and the weighted planar `p`-flux of `v` is weakly divergence free against every
smooth test supported in `O`. Then `u` is `C^∞` within the closed half plane at `q₀`. -/
def ReconstructionNoncriticalChartBootstrapPremise (p : ℝ) : Prop :=
  1 < p →
  ∀ (G : ChartPlane → Mat₂) (s u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector)
    (q₀ : ChartPlane) (r : ℝ) (β K : ℝ≥0),
    0 ≤ q₀ 0 → 0 < r → 0 < β →
    (∀ k l, ContDiffOn ℝ ∞ (fun q => G q k l) (rrClosedPatch q₀ r)) →
    (∀ q ∈ rrClosedPatch q₀ r, (G q).PosDef) →
    ContDiffOn ℝ ∞ s (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, 0 < s q) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    HolderOnWith K β v (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, v q ≠ 0) →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ φ q
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (s q) (G q)) (v q)))) = 0) →
    ContDiffWithinAt ℝ ∞ u {q | 0 ≤ q 0} q₀

set_option backward.isDefEq.respectTransparency false in
/-- The `C¹` version of `fderiv_coordinateWeight_eq_surfaceChartDifferential`: on the open half
ball the reading of a `C¹` surface function is differentiable, and its classical differential is
the chart covector. -/
theorem rrDifferentiableAt_and_chartDifferential_eq
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    {q : ChartPlane} (hq : q ∈ c.domain) :
    DifferentiableAt ℝ (f ∘ c.coordinates.symm) q ∧
      chartDifferential (f ∘ c.coordinates.symm) q = surfaceChartCovector f c q := by
  change q ∈ (c.domain : Set SurfacePlane) at hq
  rw [← c.coordinates_image_source_interior hc] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hsrc := c.source_subset hx.1
  have hxd := mdifferentiableAt_surfaceInverseChart c hc hsrc hx.2
  have hxs : x ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have hfd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f
      (c.coordinates.symm (c.coordinates x)) := (hf _).mdifferentiableAt (by decide)
  have hcomp := hfd.comp (c.coordinates x) hxd
  have hdiff : DifferentiableAt ℝ (f ∘ c.coordinates.symm) (c.coordinates x) :=
    mdifferentiableAt_iff_differentiableAt.mp hcomp
  have hchain := mfderiv_comp (c.coordinates x) hfd hxd
  rw [mfderiv_eq_fderiv, c.coordinates.left_inv hxs] at hchain
  change fderiv ℝ (f ∘ c.coordinates.symm) (c.coordinates x) = _ at hchain
  have hfder : fderiv ℝ (f ∘ c.coordinates.symm) (c.coordinates x) =
      surfaceChartDifferential f c (c.coordinates x) := by
    rw [hchain]
    unfold surfaceChartDifferential
    change _ = (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f
        (c.chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart x))))).comp
          (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart x))))
    rw [(𝓡∂ 2).left_inv, c.chart.left_inv hsrc,
      intrinsicInverseChartDeriv_eq_extended c hc hsrc hx.2]
  refine ⟨hdiff, ?_⟩
  funext l
  simp only [chartDifferential, surfaceChartCovector, hfder]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

set_option synthInstance.maxHeartbeats 240000 in
/-- **Gradient Hölder premise** (general regularity, local team: Tolksdorf, Lieberman
Theorem 1). Manuscript, proof of `prop:reg`: "The structural bounds above are the hypotheses
of the interior and boundary gradient estimates of Tolksdorf and Lieberman. Applying these
estimates for the given smooth trace on a finite covering of `M` gives `u ∈ C^{1,β}(M)`."

For the exponent `p` and the atlas `c`: let the chart metric `g` and the weight `σ > 0` be
smooth up to the boundary, and let `u` be a weak solution of the weighted `p`-Laplace equation
(zero-trace tests) whose trace is the trace of a smooth surface function. Then for every `C¹`
representative `F` of `u` the chart covector of `F` is Hölder on every closed chart core.
No noncriticality is assumed. -/
def ReconstructionGradientHolderPremise : Prop :=
  ∀ (g : SurfaceMetricInCharts c),
    (∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure) →
  ∀ (σ : M → ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ → (∀ x, 0 < σ x) →
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V), T u ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp →
    (let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) →
  ∀ (F : M → ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F →
    (∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm) →
    ∀ i, ∃ β K : ℝ≥0, 0 < β ∧
      HolderOnWith K β (surfaceChartCovector F (c i)) (c i).coordinateClosure

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] in
/-- The closed patch of half the chart radius at an inner-source point lies in the closed
chart core, and its open part lies in the open chart half ball. -/
theorem rrPatch_subsets (i : ι) {x : M} (hx : x ∈ (c i).innerSource) :
    rrClosedPatch ((c i).coordinates x) ((c i).radius / 2) ⊆ (c i).coordinateClosure ∧
      rrPatch ((c i).coordinates x) ((c i).radius / 2) ⊆ (c i).domain := by
  have hdist := ((c i).mem_innerSource_iff.mp hx).2
  have hq₀ : (c i).coordinates x = ((c i).chart x).val := rfl
  have hball : closedBall ((c i).coordinates x) ((c i).radius / 2) ⊆
      ball (c i).center.val (c i).radius := by
    intro q hq
    rw [mem_ball]
    calc dist q (c i).center.val ≤ dist q ((c i).coordinates x) +
          dist ((c i).coordinates x) (c i).center.val := dist_triangle _ _ _
      _ < (c i).radius / 2 + (c i).radius / 2 := by
          rw [hq₀]
          exact add_lt_add_of_le_of_lt (mem_closedBall.mp hq) hdist
      _ = (c i).radius := by ring
  refine ⟨fun q hq => mem_coordinateClosure_of_mem_ball (c := c) i (hball hq.1) hq.2,
    fun q hq => ⟨hball (ball_subset_closedBall hq.1), hq.2⟩⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The split of the background regularity premise.** The gradient Hölder premise (general
regularity, local team) and the planar noncritical bootstrap premise (ours) imply
`ReconstructionSmoothBackgroundPremise` for every atlas whose inner sources cover the
surface. -/
theorem reconstructionSmoothBackgroundPremise_of_split
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionGradientHolderPremise hc ho hp hpTop)
    (hboot : ReconstructionNoncriticalChartBootstrapPremise p.toReal) :
    ReconstructionSmoothBackgroundPremise hc ho hp hpTop := by
  intro g hg σ hσs hσpos ρ hρ u htr hweak F hF hnc hval
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hσ : Continuous σ := hσs.continuous
  -- the smooth boundary values
  obtain ⟨z, ⟨f, hf, hfz⟩, hTz⟩ := htr
  have hbd : EqOn F f ((𝓡∂ 2).boundary M) :=
    continuousSurface_eqOn_boundary_of_sameTrace c hc ho hpTop hp hinner u z hTz.symm
      hF.continuous hf.continuous hval hfz
  refine contMDiff_of_chartReadings hc hinner fun i x hx => ?_
  obtain ⟨β, K, hβ, hhol⟩ := hholder g hg σ hσs hσpos ρ hρ u ⟨z, ⟨f, hf, hfz⟩, hTz⟩ hweak F hF
    hval i
  obtain ⟨hKsub, hOsub⟩ := rrPatch_subsets (c := c) i hx
  set q₀ := (c i).coordinates x with hq₀
  set r := (c i).radius / 2 with hr
  have hrange : range (𝓡∂ 2) = {q : ChartPlane | 0 ≤ q 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq₀mem : q₀ ∈ range (𝓡∂ 2) := ⟨(c i).chart x, rfl⟩
  rw [hrange] at hq₀mem
  have hrpos : 0 < r := half_pos (c i).radius_pos
  have hgrad := (weakSection_closedChartCovectors hc ho hpTop u hF hval i).2
  have hv : ∀ᵐ q ∂(a).chartMeasure i, q ∈ rrPatch q₀ r →
      WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceChartCovector F (c i) q := by
    filter_upwards [hgrad] with q hq _ using hq
  rw [hrange]
  refine hboot hpR (g.coeff i) (σ ∘ (c i).coordinates.symm) (F ∘ (c i).coordinates.symm)
    (f ∘ (c i).coordinates.symm) (surfaceChartCovector F (c i)) q₀ r β K hq₀mem hrpos hβ
    (fun k l => (hg i k l).mono hKsub) (fun q hq => g.posDef i q (hKsub hq))
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσs i).mono hKsub)
    (fun q _ => hσpos _)
    (hF.continuous.comp_continuousOn ((c i).continuousOn_coordinateClosure_inverse.mono hKsub))
    (fun q hq => rrDifferentiableAt_and_chartDifferential_eq (c i) (hc i) hF (hOsub hq))
    (hhol.mono hKsub)
    (fun q hq => surfaceChartCovector_ne_zero_at (c i) (hc i) F (hKsub hq) (hnc _))
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf i).mono hKsub)
    ?_ ?_
  · intro q hq h0
    have hqt : q ∈ (c i).coordinates.target := coordinateClosure_subset_target (c i) (hKsub hq)
    have hsrc : (c i).coordinates.symm q ∈ (c i).chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
        (c i).coordinates.map_target hqt
    have hval0 : ((c i).chart ((c i).coordinates.symm q)).val 0 = 0 := by
      have h := (c i).coordinates.right_inv hqt
      change ((c i).chart ((c i).coordinates.symm q)).val = q at h
      rw [h, h0]
    exact hbd ((surfaceBoundaryPoint_iff_chart_zero (hc i) hsrc).2 hval0)
  · intro φ hφ hφs
    exact surfacePChartFlux_weak_divergence_zero hc ho hp hpTop g σ hσ hσpos ρ hρ u hweak i
      (rrPatch q₀ r) (isOpen_rrPatch q₀ r) hOsub (surfaceChartCovector F (c i)) hv φ hφ hφs

end PLaplaceGenus

#print axioms PLaplaceGenus.rrDifferentiableAt_and_chartDifferential_eq
#print axioms PLaplaceGenus.rrPatch_subsets
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_split
