import SurfaceSmoothSections
import SurfaceSmoothGradients
import SurfaceSmoothTraceValues
import SurfaceChartFluxProduct
import SurfacePartition
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Topology Filter Function
open scoped Manifold ContDiff Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : RelativelyCompactSurfaceChart M)
  (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
  {ρ : M → ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem c1_coordinateClosure_subset_target :
    c.coordinateClosure ⊆ c.coordinates.target := by
  rintro _ ⟨x, hx, rfl⟩
  apply c.coordinates.map_source
  simpa only [coordinates, OpenPartialHomeomorph.extend_source]
    using c.compact_closure_source.2 hx

include hc in
omit [T2Space M] in
private theorem contDiffOn_c1_weight_target (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 ρ) :
    ContDiffOn ℝ 1 (ρ ∘ c.coordinates.symm) c.coordinates.target := by
  intro q hq
  have hsrc : c.coordinates.symm q ∈ c.coordinates.source := c.coordinates.map_target hq
  have hsrc' : c.coordinates.symm q ∈ c.chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas hc) hsrc').1
      (hρ (c.coordinates.symm q)).contMDiffWithinAt
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
  simp only [preimage_univ, univ_inter, coordinates, c.coordinates.right_inv hq] at h
  exact h.mono (c.chart.extend_target_subset_range (I := 𝓡∂ 2))

include hc in
theorem coordinateWeight_contDiffOn_one_bounds (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 ρ) :
    ContDiffOn ℝ 1 (ρ ∘ c.coordinates.symm) (c.domain : Set _) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ (c.domain : Set _),
      |(ρ ∘ c.coordinates.symm) q| ≤ B ∧ ‖∇ (ρ ∘ c.coordinates.symm) q‖ ≤ B := by
  let f := ρ ∘ c.coordinates.symm
  let T := c.coordinates.target
  have hK := c.c1_coordinateClosure_subset_target
  have hsub := c.domain_subset_coordinateClosure hc
  have hf := c.contDiffOn_c1_weight_target hc hρ
  have huniq : UniqueDiffOn ℝ T := by
    rw [show T = (𝓡∂ 2).symm ⁻¹' c.chart.target ∩ range (𝓡∂ 2) from
      c.chart.extend_target]
    exact (𝓡∂ 2).uniqueDiffOn_preimage c.chart.open_target
  have hd := hf.continuousOn_fderivWithin huniq (by simp)
  have hgrad : ContinuousOn (gradientWithin f T) T :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn hd
  obtain ⟨B, hB⟩ := c.isCompact_coordinateClosure.exists_bound_of_continuousOn
    ((hf.continuousOn.prodMk hgrad).mono hK)
  refine ⟨hf.mono (hsub.trans hK), max 0 B, le_max_left .., fun q hq => ?_⟩
  have hn : T ∈ 𝓝 q := mem_of_superset (c.domain.isOpen.mem_nhds hq) (hsub.trans hK)
  have heq : gradientWithin f T q = ∇ f q := by
    unfold gradientWithin gradient
    rw [fderivWithin_of_mem_nhds hn]
  have hbq := (hB q (hsub hq)).trans (le_max_right 0 B)
  change ‖(f q, gradientWithin f T q)‖ ≤ _ at hbq
  rw [heq, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hbq
  exact hbq

include hc in
theorem contMDiffOne_subordinate_ambientCutoff
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ Metric.ball c.center.val c.radius) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 (c.source.indicator (ψ ∘ c.coordinates)) ∧
      tsupport (c.source.indicator (ψ ∘ c.coordinates)) ⊆ c.source := by
  classical
  let K : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' tsupport ψ
  have hKsub : K ⊆ c.chart.target := fun y hy =>
    c.closedBall_subset_target (Metric.ball_subset_closedBall (hs hy))
  have hK : IsCompact K := by
    refine IsCompact.of_isClosed_subset (s := Subtype.val ⁻¹' Metric.closedBall c.center.val c.radius) ?_ ((isClosed_tsupport (f := ψ)).preimage continuous_subtype_val)
      (fun _ hy => Metric.ball_subset_closedBall (hs hy))
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _)
  let S := c.chart.symm '' K
  have hS : IsClosed S :=
    (hK.image_of_continuousOn (c.chart.symm.continuousOn.mono hKsub)).isClosed
  have hSsub : S ⊆ c.source := image_mono fun _ hy => hs hy
  let f := c.source.indicator (ψ ∘ c.coordinates)
  have hfsub : Function.support f ⊆ S := by
    intro x hx
    have hxc : x ∈ c.source := by
      by_contra h
      exact hx (indicator_of_notMem h _)
    have hxs := c.source_subset hxc
    have hne : ψ (c.coordinates x) ≠ 0 := by
      simpa only [f, indicator_of_mem hxc, Function.comp_apply, Function.mem_support] using hx
    exact ⟨c.chart x, subset_tsupport _ hne, c.chart.left_inv hxs⟩
  have ht : tsupport f ⊆ S := closure_minimal hfsub hS
  refine ⟨fun x => ?_, ht.trans hSsub⟩
  by_cases hx : x ∈ c.source
  · have hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 (ψ ∘ c.coordinates) x :=
      hψ.contDiffAt.contMDiffAt.comp x
        (c.chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas hc) (c.source_subset hx))
    apply hg.congr_of_eventuallyEq
    filter_upwards [c.isOpen_source.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · have hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 (fun _ : M => (0 : ℝ)) x :=
      contMDiffAt_const
    apply hg.congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hSsub (ht h)))

end PLaplaceGenus.RelativelyCompactSurfaceChart

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

set_option maxHeartbeats 1400000 in
/-- A smooth surface function represents a unique compatible Sobolev section
on any finite family of relatively compact charts. -/
theorem existsUnique_contMDiffOneAtlasSection
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f) :
    ∃! u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop,
      ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm := by
  let a := toSobolevChartFamily c hc horient
  have hlocal (i : ι) :
      ∃ u : W1p volume (c i).domain p,
        W1p.value u =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] f ∘ (c i).coordinates.symm := by
    let d := c i
    let := SobolevChartFamily.isFiniteMeasure_restrict_chart d.bounded_domain
    let φ := f ∘ d.coordinates.symm
    obtain ⟨hφ, B, hB, hbound⟩ := d.coordinateWeight_contDiffOn_one_bounds (hc i) hf
    have hm : MeasurableSet (d.domain : Set ChartPlane) := d.domain.isOpen.measurableSet
    have hgrad : ContinuousOn (∇ φ) (d.domain : Set ChartPlane) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
        (hφ.continuousOn_fderiv_of_isOpen d.domain.isOpen le_rfl)
    have hv : MemLp φ p (volume.restrict (d.domain : Set ChartPlane)) := by
      refine MemLp.of_bound (hφ.continuousOn.aestronglyMeasurable hm) B ?_
      exact (ae_restrict_mem hm).mono fun q hq => by
        simpa only [Real.norm_eq_abs, φ] using (hbound q hq).1
    have hg : MemLp (∇ φ) p (volume.restrict (d.domain : Set ChartPlane)) :=
      MemLp.of_bound (hgrad.aestronglyMeasurable hm) B
        ((ae_restrict_mem hm).mono fun q hq => (hbound q hq).2)
    obtain ⟨v, hv', _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hφ hv hg
    exact ⟨v, hv'⟩
  choose u hu using hlocal
  have hucomp : u ∈ a.compatibleSubmodule hpTop := by
    apply a.mem_compatibleSubmodule_of_value_overlap hpTop
    intro i j
    have hsrc := ae_mono (Measure.restrict_mono_set volume (a.source_le i j)) (hu i)
    have htgt := (a.transition i j).ae_comp
      (ae_mono (Measure.restrict_mono_set volume (a.target_le i j)) (hu j))
    filter_upwards [hsrc, htgt, ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (a.overlapSource i j).isOpen.measurableSet] with q hq hq' ho
    change W1p.value (u i) q = W1p.value (u j) ((c i).coordinateChange (c j) q)
    change W1p.value (u j) ((c i).coordinateChange (c j) q) =
      f ((c j).coordinates.symm ((c i).coordinateChange (c j) q)) at hq'
    rw [symm_coordinateChange_eq ho] at hq'
    exact hq.trans hq'.symm
  refine ⟨⟨u, hucomp⟩, hu, fun v hv => ?_⟩
  apply Subtype.ext
  funext i
  exact W1p.ext_value (Lp.ext ((hv i).trans (hu i).symm))

end PLaplaceGenus.RelativelyCompactSurfaceChart

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

set_option backward.isDefEq.respectTransparency false in
theorem fderiv_c1_coordinateWeight_eq_surfaceChartDifferential
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    {q : SurfacePlane} (hq : q ∈ c.domain) :
    fderiv ℝ (f ∘ c.coordinates.symm) q = surfaceChartDifferential f c q := by
  change q ∈ (c.domain : Set SurfacePlane) at hq
  rw [← c.coordinates_image_source_interior hc] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hsrc := c.source_subset hx.1
  have hxd := mdifferentiableAt_surfaceInverseChart c hc hsrc hx.2
  have hxs : x ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have hfd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f
      (c.coordinates.symm (c.coordinates x)) := (hf _).mdifferentiableAt (by decide)
  have hchain := mfderiv_comp (c.coordinates x) hfd hxd
  rw [mfderiv_eq_fderiv, c.coordinates.left_inv hxs] at hchain
  change fderiv ℝ (f ∘ c.coordinates.symm) (c.coordinates x) = _ at hchain
  rw [hchain]
  unfold surfaceChartDifferential
  change _ = (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f
      (c.chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart x))))).comp
        (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm ((𝓡∂ 2) (c.chart x))))
  rw [(𝓡∂ 2).left_inv, c.chart.left_inv hsrc,
    intrinsicInverseChartDeriv_eq_extended c hc hsrc hx.2]

theorem ofLp_gradient_c1_coordinateWeight_eq_surfaceChartCovector
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    {q : SurfacePlane} (hq : q ∈ c.domain) :
    WithLp.ofLp (∇ (f ∘ c.coordinates.symm) q) = surfaceChartCovector f c q := by
  funext i
  change _ = surfaceChartDifferential f c q (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [← EuclideanSpace.inner_basisFun_real, ← c.fderiv_c1_coordinateWeight_eq_surfaceChartDifferential hc hf hq]
  change ((InnerProductSpace.toDual ℝ SurfacePlane) _)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
  simp [gradient]

set_option maxHeartbeats 1400000 in
theorem gradient_contMDiffOneAtlasSection_ae
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (hu : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm) :
    ∀ i, ∀ᵐ q ∂volume.restrict ((c i).domain : Set ChartPlane),
      WithLp.ofLp (W1p.gradient (u.1 i) q) = surfaceChartCovector f (c i) q := by
  intro i
  obtain ⟨hφ, _⟩ := (c i).coordinateWeight_contDiffOn_one_bounds (hc i) hf
  have h := W1p.gradient_ae_eq_of_contDiffOn (u.1 i) hφ (hu i)
  filter_upwards [h, ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
    with q hq hdom
  rw [hq]
  exact (c i).ofLp_gradient_c1_coordinateWeight_eq_surfaceChartCovector (hc i) hf hdom

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.existsUnique_contMDiffOneAtlasSection
#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.gradient_contMDiffOneAtlasSection_ae

open Filter Set MeasureTheory TopologicalSpace TauCeti Matrix
open scoped Manifold ContDiff ENNReal NNReal BigOperators Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop


set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A smooth test with topological support in one trimmed source has
zero coordinate gradient away from overlaps with that source. -/
theorem contMDiffOneAtlasSection_gradient_supported_in_chart
    (j : ι) {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 ψ)
    (hψs : tsupport ψ ⊆ (c j).source)
    (w : V)
    (hw : ∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i] ψ ∘ (c i).coordinates.symm) :
    ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      x ∉ ((a).overlapSource i j : Set ChartPlane) → W1p.gradient (w.val i) x = 0 := by
  have hgrad := gradient_contMDiffOneAtlasSection_ae c hc horient hpTop hψ w hw
  intro i
  filter_upwards [hgrad i, ae_restrict_mem (μ := (volume : Measure ChartPlane))
    (c i).domain.isOpen.measurableSet] with q hq hdom hno
  have hno' : (c i).coordinates.symm q ∉ tsupport ψ := by
    intro hs
    have hx := hψs hs
    change q ∈ ((c i).domain : Set ChartPlane) at hdom
    rw [← (c i).coordinates_image_source_interior (hc i)] at hdom
    obtain ⟨x, ⟨hxi, hxI⟩, rfl⟩ := hdom
    have hxs : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxi
    rw [(c i).coordinates.left_inv hxs] at hx
    exact hno ⟨x, ⟨⟨hxi, hx⟩, hxI⟩, rfl⟩
  have hcont : ContinuousAt ((c i).coordinates.symm) q :=
    ((c i).continuousOn_coordinateClosure_inverse q
      ((c i).domain_subset_coordinateClosure (hc i) hdom)).continuousAt
      (mem_of_superset ((c i).domain.isOpen.mem_nhds hdom)
        ((c i).domain_subset_coordinateClosure (hc i)))
  have hzero : (ψ ∘ (c i).coordinates.symm) =ᶠ[𝓝 q] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hno').comp_tendsto hcont
  have hd : surfaceChartDifferential ψ (c i) q = 0 := by
    rw [← (c i).fderiv_c1_coordinateWeight_eq_surfaceChartDifferential (hc i) hψ hdom,
      hzero.fderiv_eq]
    simp
  apply WithLp.ofLp_injective 2
  rw [hq]
  funext k
  change surfaceChartDifferential ψ (c i) q (EuclideanSpace.basisFun (Fin 2) ℝ k) = 0
  rw [hd, _root_.zero_apply]

end PLaplaceGenus


#print axioms PLaplaceGenus.contMDiffOneAtlasSection_gradient_supported_in_chart
