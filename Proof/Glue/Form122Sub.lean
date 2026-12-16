import SurfaceCanonicalSingularSecondResponse
import SurfaceWeightedTraceEnergyUniqueness
import SurfaceBulkProperties
import SurfaceMinimizerCovectorResponse
import SurfaceBoundaryRegularitySupplement
import SurfaceAdmissibleCollar

noncomputable section
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff BigOperators Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)

set_option backward.isDefEq.respectTransparency false in
theorem covector_coordinates_eq_zero_of_mfderiv (d : RelativelyCompactSurfaceChart M)
    (F : M → ℝ) {x : M} (hx : x ∈ d.source) (h : mfderiv HS 𝓘(ℝ) F x = 0) :
    surfaceChartCovector F d (d.coordinates x) = 0 := by
  have hsrc : x ∈ d.chart.source := d.source_subset hx
  have hy : (𝓡∂ 2).symm (d.coordinates x) = d.chart x := (𝓡∂ 2).left_inv _
  funext l
  simp only [surfaceChartCovector, surfaceChartDifferential]
  rw [hy, d.chart.left_inv hsrc, h]
  simp

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
include hc in
theorem collar_noncritical
    (hcover : (⋃ i, (c i).innerSource) = univ) (g₀ : SurfaceMetricInCharts c)
    {W : Set M} (hW : IsOpen W) {δ : ℝ} (hδ : 0 < δ)
    {F : M → ℝ}
    (hcont : ∀ i, ContinuousOn (surfaceChartCovector F (c i)) (c i).coordinateClosure)
    (hae : ∀ i, ∀ᵐ q ∂(volume.restrict ((c i).domain : Set ChartPlane)),
      (c i).coordinates.symm q ∈ W →
        δ ^ 2 ≤ lengthSq (g₀.coeff i q) (surfaceChartCovector F (c i) q)) :
    ∀ x ∈ W, mfderiv HS 𝓘(ℝ) F x ≠ 0 := by
  intro x hxW hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
  have hxs : x ∈ (c i).source := (c i).innerSource_subset_source hi
  have hxs' : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxs
  set q₀ := (c i).coordinates x with hq₀
  have hq₀cl : q₀ ∈ (c i).coordinateClosure := ⟨x, subset_closure hxs, rfl⟩
  have hcl : (c i).coordinateClosure = closure ((c i).domain : Set ChartPlane) :=
    (c i).coordinateClosure_eq_closure_domain (hc i)
  have hsymm : (c i).coordinates.symm q₀ = x := (c i).coordinates.left_inv hxs'
  have hcov0 : surfaceChartCovector F (c i) q₀ = 0 :=
    covector_coordinates_eq_zero_of_mfderiv (c i) F hxs hz
  have hφ : ContinuousWithinAt (fun q => lengthSq (g₀.coeff i q) (surfaceChartCovector F (c i) q))
      (c i).coordinateClosure q₀ :=
    (continuousAt_lengthSq _ (g₀.posDef i q₀ hq₀cl) _).comp_continuousWithinAt
      (f := fun q => (g₀.coeff i q, surfaceChartCovector F (c i) q))
      ((g₀.continuousOn i q₀ hq₀cl).prodMk (hcont i q₀ hq₀cl))
  have hφ0 : lengthSq (g₀.coeff i q₀) (surfaceChartCovector F (c i) q₀) = 0 := by
    rw [hcov0]; simp [lengthSq]
  have hlt : ∀ᶠ q in 𝓝[(c i).coordinateClosure] q₀,
      lengthSq (g₀.coeff i q) (surfaceChartCovector F (c i) q) < δ ^ 2 :=
    hφ.eventually (gt_mem_nhds (by
      show lengthSq (g₀.coeff i q₀) (surfaceChartCovector F (c i) q₀) < δ ^ 2
      rw [hφ0]; positivity))
  have hWn : ∀ᶠ q in 𝓝[(c i).coordinateClosure] q₀, (c i).coordinates.symm q ∈ W :=
    ((c i).continuousOn_coordinateClosure_inverse q₀ hq₀cl).eventually
      (hsymm ▸ hW.mem_nhds hxW)
  have hle : 𝓝[((c i).domain : Set ChartPlane)] q₀ ≤ 𝓝[(c i).coordinateClosure] q₀ :=
    nhdsWithin_mono _ ((c i).domain_subset_coordinateClosure (hc i))
  have hB : {q | (c i).coordinates.symm q ∈ W ∧
      lengthSq (g₀.coeff i q) (surfaceChartCovector F (c i) q) < δ ^ 2} ∈
        𝓝[((c i).domain : Set ChartPlane)] q₀ :=
    (hle (hWn.and hlt))
  obtain ⟨u, hu, hq₀u, hub⟩ := mem_nhdsWithin.mp hB
  have hne : (u ∩ ((c i).domain : Set ChartPlane)).Nonempty :=
    mem_closure_iff.mp (hcl ▸ hq₀cl) u hu hq₀u
  have hpos : 0 < volume (u ∩ ((c i).domain : Set ChartPlane)) :=
    (hu.inter (c i).domain.isOpen).measure_pos volume hne
  have hB0 : (volume.restrict ((c i).domain : Set ChartPlane))
      {q | (c i).coordinates.symm q ∈ W ∧
        lengthSq (g₀.coeff i q) (surfaceChartCovector F (c i) q) < δ ^ 2} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((hae i).mono fun q hq hqB =>
      absurd (hq hqB.1) (not_le.mpr hqB.2))
  have := measure_mono_null hub hB0
  rw [Measure.restrict_apply ((hu.inter (c i).domain.isOpen).measurableSet), inter_assoc,
    inter_self] at this
  exact hpos.ne' this


set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
include hc in
theorem trace_eq_of_boundary_eq
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (z₁ z₂ : (toSobolevChartFamily c hc ho).compatibleSubmodule hpTop) {f₁ f₂ : M → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hz₁ : ∀ i, W1p.value (z₁.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f₁ ∘ (c i).coordinates.symm)
    (hz₂ : ∀ i, W1p.value (z₂.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f₂ ∘ (c i).coordinates.symm)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary M, f₁ x = f₂ x) :
    surfaceBoundaryTraceL c hc ho hp hpTop z₁ = surfaceBoundaryTraceL c hc ho hp hpTop z₂ := by
  apply boundaryTraceCoordinatesL_injective (p := p) c hc
  funext i
  apply Lp.ext
  have h1 := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc ho hp hpTop z₁ hf₁ hz₁ i
  have h2 := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc ho hp hpTop z₂ hf₂ hz₂ i
  filter_upwards [h1, h2, ae_restrict_mem (c i).isOpen_innerBoundaryWindow.measurableSet]
    with y hy1 hy2 hyW
  rw [hy1, hy2]
  obtain ⟨x, hxi, hxy⟩ := hyW
  have hxsrc := (c i).source_subset ((c i).innerSource_subset_source hxi)
  have hxB : (𝓡∂ 2).IsBoundaryPoint x := by
    apply (surfaceBoundaryPoint_iff_chart_zero (hc i) hxsrc).mpr
    rw [hxy]
    exact surfaceBoundaryLine_normal _
  rw [← hxy, (c i).chart.left_inv hxsrc]
  exact hb x hxB

variable [CompactSpace M] [PreconnectedSpace M]
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "a" => toSobolevChartFamily c hc ho
local notation "P" => ENNReal.ofReal p
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a ENNReal.ofReal_ne_top
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a ENNReal.ofNat_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
local notation "T₂" => surfaceBoundaryTraceL c hc ho (p := 2) (by norm_num) ENNReal.ofNat_ne_top

include hp hp₂ in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem form122_sub [Nonempty ↥((𝓡∂ 2).boundary M)]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f) (z u : V)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm)
    (hu : T u = T z)
    (humin : ∀ w : V, T w = T z →
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ u ≤
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ w)
    (Γ : Set M) (W : Set M) (hW : IsOpen W) (hΓW : Γ ⊆ W) {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ᵐ q ∂(a).chartMeasure i,
      (c i).coordinates.symm q ∈ W →
        δ ^ 2 ≤ lengthSq ((SurfaceMetricInCharts.ofIntrinsic c hc
          g.toContinuousRiemannianMetric).coeff i q) (WithLp.ofLp (W1p.gradient (u.1 i) q)))
    (K : M → ℝ) (hK : ContMDiff HS 𝓘(ℝ) ∞ K)
    (hKΓ : tsupport (fun y : ↥((𝓡∂ 2).boundary M) => K y) ⊆ Subtype.val ⁻¹' Γ)
    (zK : V) (hzK : ∀ i, (W1p.value (zK.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      K ∘ (c i).coordinates.symm)
    (zK₂ : V₂) (hzK₂ : ∀ i, (W1p.value (zK₂.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      K ∘ (c i).coordinates.symm) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc ho g₀ σ ρ hρ
    let E := surfaceReducedEnergy (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top c hc ho g₀ σ ρ hρ
    let Qs : ℝ := sInf {e | ∃ v : V₂, T₂ v = T₂ zK₂ ∧
          (∀ i, ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.1 i) x) = 0 →
            W1p.gradient (v.1 i) x = 0) ∧
          (∀ i, Integrable (fun x => part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x)))) ((a).chartMeasure i)) ∧
          e = ∑ i, ∫ x, part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x))) ∂(a).chartMeasure i}
    Tendsto (fun t : ℝ => 2 / t ^ 2 * (E (T z + t • T zK) - E (T z) - t * fderiv ℝ E (T z) (T zK)))
        (𝓝[≠] 0) (𝓝 Qs) ∧
      Tendsto (symmetricSecondQuotient E (T z) (T zK)) (𝓝[≠] 0) (𝓝 Qs) := by
  intro g₀ part E Qs
  have hp' : 1 < P := ENNReal.one_lt_ofReal.mpr hp
  obtain ⟨u₀, F, hu₀, huE, hmin₀, hflux, hF, hval, hcov, hrest⟩ :=
    exists_canonical_subquadratic_secondResponse c hc ho hp hp₂ hcover root hroot g hσ hσpos ρ hρ hf z hz
  have huu : u = u₀ :=
    eq_of_weightedSurfaceTraceEnergy_minimizers c hc ho hp' ENNReal.ofReal_ne_top hcover root hroot
      g₀ σ hσ.continuous hσpos ρ hρ u u₀ (hu.trans hu₀.symm)
      (fun w hw => humin w (hw.trans hu)) (fun w hw => hmin₀ w (hw.trans hu₀))
  subst huu
  have hgrad := weakSection_closedChartCovectors hc ho ENNReal.ofReal_ne_top u hF hval
  have hnc : ∀ x ∈ W, mfderiv HS 𝓘(ℝ) F x ≠ 0 := by
    refine collar_noncritical c hc hcover g₀ hW hδ (fun i => (hgrad i).1) (fun i => ?_)
    filter_upwards [hcollar i, hcov i] with q h1 h2 hq
    rw [← h2]
    exact h1 hq
  have hIncl : ContMDiff (𝓡 1) HS ∞ (Subtype.val : ↥((𝓡∂ 2).boundary M) → M) :=
    (isImmersion_subtypeVal_boundary M).contMDiff
  have hb : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun y : ↥((𝓡∂ 2).boundary M) => K y) := hK.comp hIncl
  have hbU : Subtype.val '' tsupport (fun y : ↥((𝓡∂ 2).boundary M) => K y) ⊆ W :=
    fun x ⟨y, hy, hyx⟩ => hΓW (hyx ▸ hKΓ hy)
  obtain ⟨K', z₂, w₂, zₚ, k, m, hK', hK'U, hK'b, hz₂, hzₚ, hk, -, hadm, hw₂T, hQw, hmin, hlim₁, hlim₂⟩ :=
    hrest hW hnc hb hbU
  have hP : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hKT : T zK = k := hk ▸ trace_eq_of_boundary_eq c hc ho hp' ENNReal.ofReal_ne_top zK zₚ
    hK.continuous hK'.continuous hzK hzₚ (fun x hx => (hK'b ⟨x, hx⟩).symm)
  have hK₂T : T₂ zK₂ = T₂ z₂ := trace_eq_of_boundary_eq c hc ho (p := 2) (by norm_num)
    ENNReal.ofNat_ne_top zK₂ z₂ hK.continuous hK'.continuous hzK₂ hz₂
    (fun x hx => (hK'b ⟨x, hx⟩).symm)
  have hdens (v : V₂) (i : ι) (x : ChartPlane) :
      (a).singularChartDensity ENNReal.ofReal_ne_top part u v i x = part.weighted i x *
        ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
          conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
          (WithLp.ofLp (W1p.gradient (v.1 i) x))) := by
    simp only [SobolevChartFamily.singularChartDensity, hP]
    rfl
  have hLeast : IsLeast {e | ∃ v : V₂, T₂ v = T₂ zK₂ ∧
          (∀ i, ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.1 i) x) = 0 →
            W1p.gradient (v.1 i) x = 0) ∧
          (∀ i, Integrable (fun x => part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x)))) ((a).chartMeasure i)) ∧
          e = ∑ i, ∫ x, part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x))) ∂(a).chartMeasure i} m := by
    have hsum (v : V₂) : ∑ i, ∫ q, (a).singularChartDensity ENNReal.ofReal_ne_top part u v i q
        ∂(a).chartMeasure i = ∑ i, ∫ x, part.weighted i x *
          ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
            conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
            (WithLp.ofLp (W1p.gradient (v.1 i) x))) ∂(a).chartMeasure i :=
      Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall (hdens v i))
    have hae0 (v : V₂) (i : ι) (h : ∀ᵐ x ∂(a).chartMeasure i,
        W1p.gradient (u.1 i) x = 0 → W1p.gradient (v.1 i) x = 0) :
        ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.1 i) x) = 0 →
          W1p.gradient (v.1 i) x = 0 :=
      h.mono fun x hx hx0 => hx (by simpa using hx0)
    have hae1 (v : V₂) (i : ι) (h : ∀ᵐ x ∂(a).chartMeasure i,
        WithLp.ofLp (W1p.gradient (u.1 i) x) = 0 → W1p.gradient (v.1 i) x = 0) :
        ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.1 i) x = 0 →
          W1p.gradient (v.1 i) x = 0 :=
      h.mono fun x hx hx0 => hx (by simp [hx0])
    refine ⟨⟨w₂, hw₂T.trans hK₂T.symm, fun i => hae0 w₂ i (hadm.1 i),
      fun i => (hadm.2 i).congr (Filter.Eventually.of_forall (hdens w₂ i)),
      (hQw.symm.trans (hsum w₂))⟩, ?_⟩
    rintro _ ⟨v, hvT, hv0, hvi, rfl⟩
    have hvadm : SurfaceSingularAdmissible hc ho ENNReal.ofReal_ne_top part u v :=
      ⟨fun i => hae1 v i (hv0 i), fun i => (hvi i).congr
        (Filter.Eventually.of_forall (fun x => (hdens v i x).symm))⟩
    have h1 := (hmin v hvadm (hvT.trans hK₂T)).1
    rw [← hsum v]
    exact h1
  have hQs : Qs = m := hLeast.csInf_eq
  rw [hQs, hKT]
  exact ⟨hk ▸ hlim₁, hk ▸ hlim₂⟩

end PLaplaceGenus
