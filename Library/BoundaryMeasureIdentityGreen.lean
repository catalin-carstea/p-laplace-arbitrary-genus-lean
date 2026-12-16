import BoundaryMeasureIdentityChart
import SurfaceStokesGreen
import SurfaceJetsFromSmooth

/-!
# Green identity with a divergence term, for Lemma 11

For a smooth density `C`, smooth surface functions `u, w` and a subordinate
smooth partition `ρ`:

`smoothSurfaceDensityFlux C ρ u w + ∑ₖ ∫ ρₖ w div(Cₖ∇uₖ) = -∑ₖ ∫_{face} ρₖ w (Cₖ∇uₖ)₀`

(`smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing`). This extends
`smoothSurfaceDensityFlux_eq_boundaryPairing` (the case `div(C∇u) = 0`). The
first coordinate of `chartProductCoordinates` is the inward normal.

We also record the integrability facts used in the boundary-measure identity:
the divergence of a smooth field has a continuous extension to the closed chart
core, and continuous integrands localized by a partition function are
integrable on the flat face. Smooth readings satisfy the product rule for chart
covectors up to the boundary, by continuity.
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

section Chart

omit [Fintype ι]

include hc in
theorem surfaceChartCovector_eq_chartGrad {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {k : ι} {q : ChartPlane} (hq : q ∈ (c k).domain) :
    surfaceChartCovector f (c k) q = chartGrad (f ∘ (c k).coordinates.symm) q := by
  funext l
  exact surfaceChartCovector_eq_fderiv c hc hf hq l

include hc in
theorem contDiffAt_coordinateReading {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {k : ι} {q : ChartPlane} (hq : q ∈ (c k).domain) :
    ContDiffAt ℝ ∞ (f ∘ (c k).coordinates.symm) q :=
  ((c k).coordinateWeight_contDiffOn_bounds (hc k) hf).1.contDiffAt
    ((c k).domain.isOpen.mem_nhds hq)

include hc in
theorem uniqueDiffOn_coordinateClosure (k : ι) : UniqueDiffOn ℝ (c k).coordinateClosure := by
  apply uniqueDiffOn_convex
  · rw [(c k).coordinateClosure_eq_closure_domain (hc k)]
    exact (c k).convex_domain.closure
  · rw [(c k).interior_coordinateClosure_eq_domain (hc k)]
    exact (c k).domain_nonempty

include hc in
/-- The divergence of `A ∇s` on the open chart domain has a continuous
extension to the closed chart core. -/
theorem exists_continuousOn_chartDivergence (A : SurfaceConductivityDensity c)
    (hA : A.IsSmooth c) {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (k : ι) :
    ∃ D : ChartPlane → ℝ, ContinuousOn D (c k).coordinateClosure ∧
      ∀ q ∈ (c k).domain,
        chartDivergence (fun x => A.coeff k x *ᵥ surfaceChartCovector s (c k) x) q = D q := by
  set K := (c k).coordinateClosure with hKdef
  have hU := uniqueDiffOn_coordinateClosure hc k
  have hF : ContDiffOn ℝ ∞ (s ∘ (c k).coordinates.symm) K :=
    DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hs k
  have hF' : ContDiffOn ℝ 1 (fderivWithin ℝ (s ∘ (c k).coordinates.symm) K) K :=
    hF.fderivWithin hU (by simp)
  let X : ChartPlane → Covector := fun x => A.coeff k x *ᵥ
    fun m => fderivWithin ℝ (s ∘ (c k).coordinates.symm) K x (EuclideanSpace.single m 1)
  have hX : ∀ l, ContDiffOn ℝ 1 (fun x => X x l) K := by
    intro l
    simp only [X, mulVec, dotProduct]
    exact ContDiffOn.sum fun m _ =>
      ((hA k l m).of_le (by simp)).mul (hF'.clm_apply contDiffOn_const)
  refine ⟨fun q => ∑ l, fderivWithin ℝ (fun x => X x l) K q (EuclideanSpace.single l 1), ?_, ?_⟩
  · exact continuousOn_finsetSum _ fun l _ =>
      ((hX l).continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const
  · intro q hq
    have hnK (x : ChartPlane) (hx : x ∈ (c k).domain) : K ∈ 𝓝 x :=
      mem_of_superset ((c k).domain.isOpen.mem_nhds hx) ((c k).domain_subset_coordinateClosure (hc k))
    have hev : (fun x => A.coeff k x *ᵥ surfaceChartCovector s (c k) x) =ᶠ[𝓝 q] X := by
      filter_upwards [(c k).domain.isOpen.mem_nhds hq] with x hx
      simp only [X]
      congr 1
      funext m
      rw [surfaceChartCovector_eq_fderiv c hc hs hx m, fderivWithin_of_mem_nhds (hnK x hx)]
    rw [chartDivergence_congr hev]
    unfold chartDivergence
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderivWithin_of_mem_nhds (hnK q hq)]

include hc in
/-- Localized divergence integrands are integrable on the open chart domain. -/
theorem integrableOn_domain_mul_chartDivergence (A : SurfaceConductivityDensity c)
    (hA : A.IsSmooth c) {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s)
    {θ : M → ℝ} (hθ : Continuous θ) (k : ι) :
    IntegrableOn (fun q => θ ((c k).coordinates.symm q) *
        chartDivergence (fun x => A.coeff k x *ᵥ surfaceChartCovector s (c k) x) q)
      ((c k).domain : Set ChartPlane) := by
  obtain ⟨D, hD, hDq⟩ := exists_continuousOn_chartDivergence hc A hA hs k
  have hθc : ContinuousOn (fun q => θ ((c k).coordinates.symm q)) (c k).coordinateClosure :=
    hθ.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse
  exact (integrableOn_domain_of_continuousOn_coordinateClosure c hc k (hθc.mul hD)).congr_fun
    (fun q hq => by simp only [Pi.mul_apply, hDq q hq]) (c k).domain.isOpen.measurableSet

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem exists_source_of_mem_ball (k : ι) {q : ChartPlane}
    (hq : q ∈ ball (c k).center.val (c k).radius) (h0 : 0 ≤ q 0) :
    ∃ x ∈ (c k).source, (c k).coordinates x = q := by
  let z : EuclideanHalfSpace 2 := ⟨q, h0⟩
  have hz : z ∈ (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      ball (c k).center.val (c k).radius := hq
  have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
  refine ⟨(c k).chart.symm z, ⟨z, hz, rfl⟩, ?_⟩
  change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) = q
  rw [(c k).chart.right_inv hzt]
  rfl

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinates_symm_coordinates {k : ι} {x : M} (hx : x ∈ (c k).source) :
    (c k).coordinates.symm ((c k).coordinates x) = x :=
  (c k).coordinates.left_inv (by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c k).source_subset hx)

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem mem_coordinateClosure_of_mem_ball (k : ι) {q : ChartPlane}
    (hq : q ∈ ball (c k).center.val (c k).radius) (h0 : 0 ≤ q 0) :
    q ∈ (c k).coordinateClosure := by
  obtain ⟨x, hx, rfl⟩ := exists_source_of_mem_ball k hq h0
  exact ⟨x, subset_closure hx, rfl⟩

theorem face_mem_coordinateClosure (k : ι) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius) :
    chartProductCoordinates.symm (0, y) ∈ (c k).coordinateClosure :=
  mem_coordinateClosure_of_mem_ball k hy (by rw [chartProductCoordinates_symm_apply_zero])

include hc in
/-- Points of the flat chart face are boundary points of the surface. -/
theorem face_mem_boundary (k : ι) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius) :
    (c k).coordinates.symm (chartProductCoordinates.symm (0, y)) ∈ (𝓡∂ 2).boundary M := by
  have h0 : (chartProductCoordinates.symm (0, y) : ChartPlane) 0 = 0 :=
    chartProductCoordinates_symm_apply_zero 0 y
  obtain ⟨x, hx, hxq⟩ := exists_source_of_mem_ball k hy h0.ge
  rw [← hxq, coordinates_symm_coordinates hx]
  have hsrc : x ∈ (c k).chart.source := (c k).source_subset hx
  refine (surfaceBoundaryPoint_iff_chart_zero (hc k) hsrc).2 ?_
  have : (c k).coordinates x = ((c k).chart x).val := rfl
  rw [← this, hxq, h0]

/-- Continuous integrands localized by a function supported in the chart
source are integrable on the flat face. -/
theorem integrableOn_face [CompactSpace M] (k : ι) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ (c k).source) {F : ChartPlane → ℝ}
    (hF : ContinuousOn F (c k).coordinateClosure) :
    IntegrableOn (fun y => ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
        F (chartProductCoordinates.symm (0, y)))
      {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius} := by
  let e : ℝ → ChartPlane := fun y => chartProductCoordinates.symm (0, y)
  have he : Continuous e :=
    chartProductCoordinates.symm.continuous.comp (continuous_const.prodMk continuous_id)
  let S : Set ℝ := e ⁻¹' ball (c k).center.val (c k).radius
  have hSo : IsOpen S := isOpen_ball.preimage he
  let K : Set ChartPlane := (c k).coordinates '' tsupport ψ
  have hK : IsCompact K :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn
      ((c k).chart.continuousOn_extend.mono (by
        rw [OpenPartialHomeomorph.extend_source]; exact hψs.trans (c k).source_subset))
  have hKU : K ⊆ ball (c k).center.val (c k).radius := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hψs hx
    have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
    change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) ∈ ball (c k).center.val (c k).radius
    rw [(c k).chart.right_inv hzt]
    exact hz
  let K' : Set ℝ := e ⁻¹' K
  have hK'c : IsCompact K' := by
    refine (hK.image (PiLp.continuous_apply 2 _ 1)).of_isClosed_subset
      (hK.isClosed.preimage he) ?_
    intro y hy
    exact ⟨e y, hy, chartProductCoordinates_symm_apply_one 0 y⟩
  have hK'S : K' ⊆ S := fun y hy => hKU hy
  have hmap : MapsTo e S (c k).coordinateClosure := fun y hy => face_mem_coordinateClosure k hy
  have hg : ContinuousOn (fun y => ψ ((c k).coordinates.symm (e y)) * F (e y)) S :=
    ((hψ.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse).comp
      he.continuousOn hmap).mul (hF.comp he.continuousOn hmap)
  refine ((hg.mono hK'S).integrableOn_compact hK'c).of_forall_sdiff_eq_zero
    hSo.measurableSet fun y hy => ?_
  have h0 : (e y : ChartPlane) 0 = 0 := chartProductCoordinates_symm_apply_zero 0 y
  obtain ⟨x, hx, hxq⟩ := exists_source_of_mem_ball (q := e y) k hy.1 h0.ge
  have hxs : x ∉ tsupport ψ := fun h => hy.2 (show e y ∈ K from ⟨x, h, hxq⟩)
  change ψ ((c k).coordinates.symm (e y)) * F (e y) = 0
  rw [← hxq, coordinates_symm_coordinates hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]

include hc in
/-- Product rule for chart covectors of smooth functions, up to the boundary. -/
theorem surfaceChartCovector_mul_eqOn {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (k : ι) :
    EqOn (surfaceChartCovector (fun x => f x * g x) (c k))
      (fun q => f ((c k).coordinates.symm q) • surfaceChartCovector g (c k) q +
        g ((c k).coordinates.symm q) • surfaceChartCovector f (c k) q)
      (c k).coordinateClosure := by
  have hfg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => f x * g x) := hf.mul hg
  have hinv := (c k).continuousOn_coordinateClosure_inverse
  refine EqOn.of_subset_closure (s := ((c k).domain : Set ChartPlane)) ?_
    (surfaceChartCovector_continuousOn _ hfg (c k) (hc k))
    (((hf.continuous.comp_continuousOn hinv).smul
        (surfaceChartCovector_continuousOn _ hg (c k) (hc k))).add
      ((hg.continuous.comp_continuousOn hinv).smul
        (surfaceChartCovector_continuousOn _ hf (c k) (hc k))))
    ((c k).domain_subset_coordinateClosure (hc k))
    (by rw [(c k).coordinateClosure_eq_closure_domain (hc k)])
  intro q hq
  dsimp only
  rw [surfaceChartCovector_eq_chartGrad hc hfg hq, surfaceChartCovector_eq_chartGrad hc hf hq,
    surfaceChartCovector_eq_chartGrad hc hg hq]
  exact chartGrad_mul (differentiableAt_coordinateReading c hc hf hq)
    (differentiableAt_coordinateReading c hc hg hq)

end Chart

omit [Fintype ι] in
include hc in
set_option maxHeartbeats 1000000 in
/-- **Chart Green identity with a divergence term.** For `ψ` smooth with
topological support in the source of chart `k`:
`∫ ⟨∇ψ, Cₖ∇u⟩ + ∫ ψ div(Cₖ∇u) = -∫_{face} ψ (Cₖ∇u)₀`. -/
theorem chart_densityFlux_add_div_eq_boundary [CompactSpace M] (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) {u ψ : M → ℝ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (k : ι) (hψs : tsupport ψ ⊆ (c k).source) :
    (∫ q in ((c k).domain : Set ChartPlane),
        surfaceChartCovector ψ (c k) q ⬝ᵥ C.coeff k q *ᵥ surfaceChartCovector u (c k) q) +
      (∫ q in ((c k).domain : Set ChartPlane), ψ ((c k).coordinates.symm q) *
        chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x) q) =
      -∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  let U : Set ChartPlane := ball (c k).center.val (c k).radius
  let Φ : ChartPlane → Covector := fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x
  have hsub : U ∩ {q | 0 ≤ q 0} ⊆ (c k).coordinateClosure := fun q hq =>
    mem_coordinateClosure_of_mem_ball k hq.1 hq.2
  let K : Set ChartPlane := (c k).coordinates '' tsupport ψ
  have hK : IsCompact K :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn
      ((c k).chart.continuousOn_extend.mono (by
        rw [OpenPartialHomeomorph.extend_source]; exact hψs.trans (c k).source_subset))
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hψs hx
    have hzt := (c k).closedBall_subset_target (ball_subset_closedBall hz)
    change (𝓡∂ 2) ((c k).chart ((c k).chart.symm z)) ∈ U
    rw [(c k).chart.right_inv hzt]
    exact hz
  have hvK : ∀ q ∈ U, 0 ≤ q 0 → q ∉ K → (ψ ∘ (c k).coordinates.symm) q = 0 := by
    intro q hq h0 hqK
    obtain ⟨x, hx, rfl⟩ := exists_source_of_mem_ball k hq h0
    rw [Function.comp_apply, coordinates_symm_coordinates hx]
    exact image_eq_zero_of_notMem_tsupport fun h => hqK ⟨x, h, rfl⟩
  have hv : ContinuousOn (ψ ∘ (c k).coordinates.symm) (U ∩ {q | 0 ≤ q 0}) :=
    (hψ.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse).mono hsub
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have h2 : ContinuousOn (fun x => (C.coeff k x, surfaceChartCovector u (c k) x))
      (c k).coordinateClosure :=
    (C.continuousOn k).prodMk (surfaceChartCovector_continuousOn u hu (c k) (hc k))
  have hΦc := hm.comp_continuousOn h2
  have hΦd : ∀ q ∈ U, 0 < q 0 → ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q := by
    intro q hq h0 l
    have hqd : q ∈ (c k).domain := ⟨hq, h0⟩
    have hn : ((c k).domain : Set ChartPlane) ∈ 𝓝 q := (c k).domain.isOpen.mem_nhds hqd
    have hncl : (c k).coordinateClosure ∈ 𝓝 q :=
      mem_of_superset hn ((c k).domain_subset_coordinateClosure (hc k))
    have hev : (fun x => Φ x l) =ᶠ[𝓝 q] fun x => ∑ m : Fin 2, C.coeff k x l m *
        fderiv ℝ (u ∘ (c k).coordinates.symm) x (EuclideanSpace.single m 1) := by
      filter_upwards [hn] with x hx
      simp only [Φ, mulVec, dotProduct, surfaceChartCovector_eq_fderiv c hc hu hx]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hCd (m : Fin 2) : DifferentiableAt ℝ (fun x => C.coeff k x l m) q :=
      ((hC k l m).differentiableOn (by simp) q
        ((c k).domain_subset_coordinateClosure (hc k) hqd)).differentiableAt hncl
    have hud : ContDiffAt ℝ ∞ (u ∘ (c k).coordinates.symm) q :=
      ((c k).coordinateWeight_contDiffOn_bounds (hc k) hu).1.contDiffAt hn
    have hfd : DifferentiableAt ℝ (fderiv ℝ (u ∘ (c k).coordinates.symm)) q :=
      (hud.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    exact DifferentiableAt.fun_sum fun m _ =>
      (hCd m).mul (hfd.clm_apply (differentiableAt_const _))
  have hUH : MeasurableSet (U ∩ {q : ChartPlane | 0 < q 0}) :=
    (c k).domain.isOpen.measurableSet
  have hint₁ : IntegrableOn (fun q => surfaceChartCovector ψ (c k) q ⬝ᵥ Φ q)
      (U ∩ {q | 0 < q 0}) := by
    have h := integrableOn_domain_of_continuousOn_coordinateClosure c hc k
      (continuousOn_weighted_densityPairing c hc C (fun _ => (1 : ℝ)) continuous_const hψ hu k)
    exact h.congr_fun (fun q _ => by simp [Φ]) hUH
  have hint₂ : IntegrableOn (fun q => (ψ ∘ (c k).coordinates.symm) q * chartDivergence Φ q)
      (U ∩ {q | 0 < q 0}) :=
    integrableOn_domain_mul_chartDivergence hc C hC hu hψ.continuous k
  exact chartHalfBall_green_of_gradient isOpen_ball hK hKU
    (ψ ∘ (c k).coordinates.symm) Φ (surfaceChartCovector ψ (c k)) hvK hv
    (hΦc.mono hsub)
    (fun q hq h0 => differentiableAt_coordinateReading c hc hψ (show q ∈ (c k).domain from ⟨hq, h0⟩))
    hΦd
    (fun q hq h0 l => (surfaceChartCovector_eq_fderiv c hc hψ
      (show q ∈ (c k).domain from ⟨hq, h0⟩) l).symm)
    hint₁ hint₂

include hc horient in
/-- **Green identity with a divergence term.** For a smooth density `C`,
smooth `u, w` and a subordinate smooth partition `ρ`,
`smoothSurfaceDensityFlux C ρ u w + ∑ₖ ∫ ρₖ w div(Cₖ∇uₖ)` is the flat-face
boundary pairing `-∑ₖ ∫ ρₖ w (Cₖ∇uₖ)₀`. -/
theorem smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing [CompactSpace M]
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {u w : M → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w) :
    smoothSurfaceDensityFlux C ρ u w +
        ∑ k, ∫ q in ((c k).domain : Set ChartPlane),
          ρ k ((c k).coordinates.symm q) * w ((c k).coordinates.symm q) *
            chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector u (c k) x) q =
      -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          w ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  have hψ (k : ι) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ρ k x * w x) :=
    (ρ k).contMDiff.mul hw
  obtain ⟨u', hu', -⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2)
    ENNReal.ofNat_ne_top hu
  rw [smoothSurfaceDensityFlux_eq_sum_partition hc C ρ hu hw, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨v', hv', -⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2)
    ENNReal.ofNat_ne_top (hψ k)
  have hψs : tsupport (fun x => ρ k x * w x) ⊆ (c k).source :=
    (tsupport_mul_subset_left).trans (hρ k)
  rw [← surfaceDensityFlux_eq_smooth hc horient C ρ hu (hψ k) u' v' hu' hv',
    surfaceDensityFlux_eq_single_chart hc horient C ρ hρ hu (hψ k) k hψs u' v' hu' hv']
  exact chart_densityFlux_add_div_eq_boundary hc C hC hu (hψ k) k hψs

include hc in
/-- Symmetry of the smooth density flux. -/
theorem smoothSurfaceDensityFlux_comm (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (u w : M → ℝ) :
    smoothSurfaceDensityFlux C ρ u w = smoothSurfaceDensityFlux C ρ w u := by
  unfold smoothSurfaceDensityFlux
  refine Finset.sum_congr rfl fun i _ =>
    setIntegral_congr_fun (c i).domain.isOpen.measurableSet fun q hq => ?_
  have hT : (C.coeff i q)ᵀ = C.coeff i q := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (C.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq)).isHermitian
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hT]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuousOn_chartDivergence
#print axioms PLaplaceGenus.integrableOn_face
#print axioms PLaplaceGenus.surfaceChartCovector_mul_eqOn
#print axioms PLaplaceGenus.chart_densityFlux_add_div_eq_boundary
#print axioms PLaplaceGenus.smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing
#print axioms PLaplaceGenus.smoothSurfaceDensityFlux_comm
