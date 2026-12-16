import WolffSurfaceSobolevC1Read
import SurfaceJetsFromSmooth

noncomputable section

open Set Function Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal Gradient Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A smooth surface function has smooth readings within each closed chart core. -/
theorem wolff_contDiffOn_coordinateClosure_one_of_contMDiff
    [T2Space M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) 1 f) (i : ι) :
    ContDiffOn ℝ 1 (f ∘ (c i).coordinates.symm) (c i).coordinateClosure := by
  have htarget : (c i).coordinateClosure ⊆ (c i).coordinates.target := by
    rintro q ⟨x, hx, rfl⟩
    apply (c i).coordinates.map_source
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).compact_closure_source.2 hx
  have hs : ContDiffOn ℝ 1 (f ∘ (c i).coordinates.symm) (c i).coordinates.target := by
    intro q hq
    have hsrc : (c i).coordinates.symm q ∈ (c i).chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).coordinates.map_target hq
    have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
      (IsManifold.subset_maximalAtlas (hc i)) hsrc).1
        (hf ((c i).coordinates.symm q)).contMDiffWithinAt
    rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
    simp only [preimage_univ, univ_inter, coordinates, (c i).coordinates.right_inv hq] at h
    exact h.mono ((c i).chart.extend_target_subset_range (I := 𝓡∂ 2))
  exact hs.mono htarget

set_option backward.isDefEq.respectTransparency false in
theorem surfaceChartCovector_continuousOn_one [T2Space M]
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ)) 1 f)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ContinuousOn (surfaceChartCovector f c) c.coordinateClosure := by
  have htarget : MapsTo (𝓡∂ 2).symm c.coordinateClosure c.chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := c.compact_closure_source.2 hx
    have ht := c.coordinates.map_source (show x ∈ c.coordinates.source by
      simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
        using hx')
    exact ((c.chart.extend_target (I := 𝓡∂ 2)) ▸ ht).1
  let T := TangentBundle (𝓘(ℝ, ℝ)) ℝ
  let snd : T → ℝ := fun p => p.2
  have hsnd : Continuous snd := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h := (FiberBundle.continuousAt_totalSpace ℝ (id : T → T)
      (x₀ := p)).1 continuousAt_id
    have heq : (fun q : T =>
        (trivializationAt ℝ (TangentSpace (𝓘(ℝ, ℝ))) p.proj q).2) = snd := by
      funext q
      exact congrArg Prod.snd (trivializationAt_model_space_apply q p.proj)
    rw [← heq]
    exact h.2
  let tf : TangentBundle (𝓡∂ 2) M → T := tangentMap (𝓡∂ 2) (𝓘(ℝ, ℝ)) f
  have htf : Continuous tf := hf.continuous_tangentMap (by decide)
  apply continuousOn_pi.mpr
  intro i
  let w : SurfacePlane := EuclideanSpace.basisFun (Fin 2) ℝ i
  let v (y : EuclideanHalfSpace 2) : TangentBundle (𝓡∂ 2) M :=
    ⟨c.chart.symm y, intrinsicInverseChartDeriv c y w⟩
  have hv : ContinuousOn v c.chart.target := intrinsicInverseChartDeriv_continuousOn c hc w
  have hsymm : ContinuousOn (𝓡∂ 2).symm c.coordinateClosure := (𝓡∂ 2).continuousOn_symm
  have hlocal : ContinuousOn (v ∘ (𝓡∂ 2).symm) c.coordinateClosure :=
    hv.comp hsymm htarget
  change ContinuousOn ((snd ∘ tf) ∘ (v ∘ (𝓡∂ 2).symm)) c.coordinateClosure
  exact (hsnd.comp htf).comp_continuousOn hlocal

set_option backward.isDefEq.respectTransparency false in
theorem fderiv_coordinateWeight_eq_surfaceChartDifferential_one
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

theorem ofLp_gradient_coordinateWeight_eq_surfaceChartCovector_one
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    {q : SurfacePlane} (hq : q ∈ c.domain) :
    WithLp.ofLp (∇ (f ∘ c.coordinates.symm) q) = surfaceChartCovector f c q := by
  funext i
  change _ = surfaceChartDifferential f c q (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [← EuclideanSpace.inner_basisFun_real, ← fderiv_coordinateWeight_eq_surfaceChartDifferential_one c hc hf hq]
  change ((InnerProductSpace.toDual ℝ SurfacePlane) _)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
  simp [gradient]


/-- A C¹ representative on the compact trace surface carries its actual
compatible W¹,ᵖ section without choosing independent chart jets. -/
theorem exists_compatibleSurfaceSobolev_of_contMDiff_one
    [T2Space M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (f : M → ℝ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f) :
    ∃ u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop,
      (∀ i, (W1p.value (u.val i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        f ∘ (c i).coordinates.symm) ∧
      ∀ i, ∀ᵐ q ∂volume.restrict ((c i).domain : Set ChartPlane),
        WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceChartCovector f (c i) q := by
  let v i q := WithLp.toLp 2 (surfaceChartCovector f (c i) q)
  have hRead (i : ι) := wolff_contDiffOn_coordinateClosure_one_of_contMDiff c hc hf i
  have hv (i : ι) : ContinuousOn (v i) (c i).coordinateClosure :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (surfaceChartCovector_continuousOn_one f hf (c i) (hc i))
  have hFirst (i : ι) (q : ChartPlane) (hq : q ∈ (c i).domain) :
      HasGradientAt (f ∘ (c i).coordinates.symm) (v i q) q := by
    have he := ofLp_gradient_coordinateWeight_eq_surfaceChartCovector_one (c i) (hc i) hf hq
    have hd := ((hRead i).mono ((c i).domain_subset_coordinateClosure (hc i)) q hq).contDiffAt
      ((c i).domain.isOpen.mem_nhds hq)
    change HasGradientAt (f ∘ (c i).coordinates.symm) (WithLp.toLp 2 _) q
    rw [← he]
    exact (hd.differentiableAt (by decide)).hasGradientAt
  obtain ⟨u, hu, hug⟩ := exists_compatibleSurfaceSobolev_of_closedC1_reads c hc horient hpTop f v
    (fun i => (hRead i).continuousOn) hv
    (fun i => (hRead i).mono ((c i).domain_subset_coordinateClosure (hc i))) hFirst
  refine ⟨u, hu, fun i => ?_⟩
  filter_upwards [hug i] with q hq
  exact congrArg WithLp.ofLp hq

#print axioms exists_compatibleSurfaceSobolev_of_contMDiff_one
end PLaplaceGenus.Wolff
