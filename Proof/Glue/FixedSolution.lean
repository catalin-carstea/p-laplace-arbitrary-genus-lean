import Proof.Glue.FixedGradient
import SurfaceFlatStrongFixedTraceTheorem
import SurfaceBulkProperties
import SurfaceSmoothIntrinsicMetricRead
import SurfaceMetricCoefficientExt

/-!
# Theorem 1.4 glue: the development's variational solution in the reference's form

For a solution `u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ` whose
coefficient field `A` reads the chart metric `gChart` on the closed cores:

* `SurfaceFlatFixedTraceSolution.surfaceBulk_eq`: the reference bulk energy of `gChart` is the
  solution's energy;
* `SurfaceFlatFixedTraceSolution.bulk_le`: the solution minimises the reference bulk energy in
  its trace class;
* `SurfaceFlatFixedTraceSolution.contMDiff_two`: its value is `C²` on the surface;
* `SurfaceFlatFixedTraceSolution.atlasHolderNorm_sub_le`: the reference `C^{2,α}` norm of
  `U - ℓ` is at most `4 ‖z - z₀‖`;
* `SurfaceFlatFixedTraceSolution.surfaceJetCovector_eq`: the jet covector is the intrinsic chart
  covector of the value.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : 1 < p} {hfin : p ≠ ⊤}
  {ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ}
  {hρ : ρ.IsSubordinate (fun i => (c i).source)}
  {A : surfaceMetricCoefficientSpace c α} {z : SurfaceJets α c} {ℓ : M → ℝ}

omit [CompactSpace M] [PreconnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem SurfaceFlatFixedTraceSolution.surfaceBulk_eq
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ)
    (gChart : SurfaceMetricInCharts c)
    (hA : ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A.val = gChart.coeff i x)
    (v : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hfin) :
    surfaceBulk hfin c hc horient gChart (fun _ => 1) ρ hρ v =
      surfaceBulk hfin c hc horient u.metric (fun _ => 1) ρ hρ v := by
  unfold surfaceBulk
  refine Finset.sum_congr rfl fun i _ =>
    setIntegral_congr_fun (c i).domain.isOpen.measurableSet fun x hx => ?_
  have hx' : x ∈ (c i).coordinateClosure := (c i).domain_subset_coordinateClosure (hc i) hx
  have hm : (surfaceWeightedPartition c hc horient gChart (fun _ => 1) ρ hρ).metric i x =
      (surfaceWeightedPartition c hc horient u.metric (fun _ => 1) ρ hρ).metric i x := by
    change gChart.coeff i x = u.metric.coeff i x
    rw [u.metric_read i x]
    exact (hA i ⟨x, hx'⟩).symm
  simp only [SobolevChartFamily.chartEnergyDensity, hm]
  rfl

omit [CompactSpace M] [PreconnectedSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem SurfaceFlatFixedTraceSolution.bulk_le
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ)
    (gChart : SurfaceMetricInCharts c)
    (hA : ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A.val = gChart.coeff i x)
    (w : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hfin)
    (hw : surfaceBoundaryTraceL c hc horient hp hfin w =
      surfaceBoundaryTraceL c hc horient hp hfin u.lift) :
    surfaceBulk hfin c hc horient gChart (fun _ => 1) ρ hρ u.weakSolution ≤
      surfaceBulk hfin c hc horient gChart (fun _ => 1) ρ hρ w := by
  rw [u.surfaceBulk_eq c hc horient gChart hA, u.surfaceBulk_eq c hc horient gChart hA]
  exact u.minimizer w hw

omit [CompactSpace M] [PreconnectedSpace M] [Fact (1 ≤ p)] in
theorem SurfaceFlatFixedTraceSolution.contMDiff_two [Fact (1 ≤ p)]
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ)
    (hcover : (⋃ i, (c i).innerSource) = univ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 u.value :=
  contMDiff_of_contDiffOn_coordinateClosure c hc hcover (n := 2) fun i =>
    (SurfaceFlatFixedTraceSolution.chart_regular c hc horient u i).1

omit [CompactSpace M] [PreconnectedSpace M] [Fact (1 ≤ p)] in
theorem SurfaceFlatFixedTraceSolution.surfaceJetCovector_eq [Fact (1 ≤ p)]
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ)
    (hcover : (⋃ i, (c i).innerSource) = univ) (i : ι) {q : SurfacePlane}
    (hq : q ∈ (c i).coordinateClosure) :
    surfaceJetCovector c z i q = surfaceChartCovector u.value (c i) q := by
  rw [(surfaceJetValue_quantitative_chart_read c hc z u.chart_value i).1 q hq]
  exact (surfaceChartCovector_eq_fderivWithin_of_contDiffOn (c i) (hc i)
    ((u.contMDiff_two c hc horient hcover).of_le (by norm_num))
    ((SurfaceFlatFixedTraceSolution.chart_regular c hc horient u i).1.of_le (by norm_num)) hq).symm

omit [CompactSpace M] [PreconnectedSpace M] [Fact (1 ≤ p)] in
theorem SurfaceFlatFixedTraceSolution.atlasHolderNorm_sub_le [Fact (1 ≤ p)]
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ) {z₀ : SurfaceJets α c}
    (hℓ : ∀ i (x : (c i).coordinateClosure),
      ℓ ((c i).coordinates.symm x) = surfaceJetChartValue c z₀ i x) :
    atlasHolderNorm c 2 (α : ℝ) (fun x => u.value x - ℓ x) ≤ 4 * (‖z - z₀‖₊ : ℝ≥0∞) := by
  refine iSup_le fun i => ?_
  have hK' := (c i).coordinateClosure_eq_closure_domain (hc i)
  have hKi := (c i).interior_coordinateClosure_eq_domain (hc i)
  have hKu : UniqueDiffOn ℝ (c i).coordinateClosure :=
    uniqueDiffOn_convex (hK' ▸ (c i).convex_domain.closure) (hKi ▸ (c i).domain_nonempty)
  obtain ⟨hb, hH⟩ := SurfaceFlatFixedTraceSolution.chart_quantitative_difference c hc horient u
    hℓ i
  exact holderNormWithin_two_le hKu (B := ‖z - z₀‖₊) (α := α)
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2.1) (fun x hx => (hb x hx).2.2) hH

omit [CompactSpace M] [PreconnectedSpace M] [Fact (1 ≤ p)] in
/-- **Gradient floor.** The development's chart lower bound on the jet covector in the pulled
back flat metric gives, at every point, a `g₀`-unit tangent vector on which `dU ≥ s₀ / 2`. -/
theorem SurfaceFlatFixedTraceSolution.exists_gradient_floor [Fact (1 ≤ p)]
    (u : SurfaceFlatFixedTraceSolution c hc horient hp hfin ρ hρ A z ℓ)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → SurfacePlane) (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ)
    (hκimm : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) κ x))
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (hG₀ : G₀.PosDef) (a : Fin 2 → ℝ) (ha : a ≠ 0)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    (hlow : ∀ i (x : (c i).coordinateClosure), lengthSq G₀ a / 4 <
      lengthSq ((surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hκimm G₀ hG₀).coeff
        i x) (surfaceJetCovector c z i x)) (x : M) :
    ∃ v : TangentSpace (𝓡∂ 2) x, g₀.inner x v v ≤ 1 ∧
      Real.sqrt (a ⬝ᵥ G₀⁻¹ *ᵥ a) / 2 ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) u.value x v := by
  set g₀d := surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hκimm G₀ hG₀ with hg₀d
  have hx : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hxs : x ∈ (c i).chart.source := ((c i).mem_innerSource_iff.mp hi).1
  set q := (c i).coordinates x with hqdef
  have hq : q ∈ (c i).coordinateClosure :=
    (c i).coordinates_mem_coordinateClosure ((c i).innerSource_subset_source hi)
  have hl : lengthSq G₀ a / 4 < lengthSq (g₀d.coeff i q) (surfaceChartCovector u.value (c i) q) := by
    rw [← u.surfaceJetCovector_eq c hc horient hcover i hq]
    exact hlow i ⟨q, hq⟩
  have hs : 0 < lengthSq G₀ a := hG₀.inv.dotProduct_mulVec_pos ha
  have hfloor : Real.sqrt (a ⬝ᵥ G₀⁻¹ *ᵥ a) / 2 ≤
      Real.sqrt (lengthSq (g₀d.coeff i q) (surfaceChartCovector u.value (c i) q)) := by
    have hroot := Real.sqrt_le_sqrt hl.le
    have hfour : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
      rw [hfour, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
    rw [Real.sqrt_div hs.le, hsqrt] at hroot
    exact hroot
  have hG : ((surfaceDevelopingJacobian κ (c i) q)ᵀ * G₀ *
      surfaceDevelopingJacobian κ (c i) q).det ≠ 0 :=
    (g₀d.posDef i q hq).det_pos.ne'
  obtain ⟨v, hv1, hv2⟩ := exists_unit_tangent_of_lengthSq κ hκ G₀ g₀ hg₀ u.value (c i) q hG hfloor
  have hxq : (c i).chart.symm ((𝓡∂ 2).symm q) = x := by
    rw [hqdef, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      ModelWithCorners.left_inv, (c i).chart.left_inv hxs]
  rw [← hxq]
  exact ⟨v, hv1, hv2⟩

/-- Arithmetic of the final constant. -/
theorem four_nnnorm_le_ofReal_mul {E : Type*} [SeminormedAddCommGroup E] (w : E) {K : ℝ}
    {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) (hK : 0 ≤ K) (hw : ‖w‖ ≤ K * (4 * δ.toReal)) :
    4 * (‖w‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (16 * K) * δ := by
  have h4 : (4 : ℝ≥0∞) * (‖w‖₊ : ℝ≥0∞) = ENNReal.ofReal (4 * ‖w‖) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    simp
  rw [h4, ← ENNReal.ofReal_toReal hδ, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [ENNReal.toReal_nonneg (a := δ)])

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.SurfaceFlatFixedTraceSolution.bulk_le
#print axioms PLaplaceGenus.DirichletHolder.SurfaceFlatFixedTraceSolution.atlasHolderNorm_sub_le
#print axioms PLaplaceGenus.DirichletHolder.SurfaceFlatFixedTraceSolution.exists_gradient_floor
