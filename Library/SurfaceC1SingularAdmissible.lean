import SurfaceAdmissibleCollar
import SurfaceC1AtlasAssembly

open Filter MeasureTheory Set Matrix TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

noncomputable section

namespace PLaplaceGenus

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]

theorem surfaceChartCovector_continuousOn_c1 [T2Space M]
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

end

end PLaplaceGenus

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local notation "a" => toSobolevChartFamily c hc horient
local notation "V₂" => SobolevChartFamily.compatibleSubmodule a (p := 2) ENNReal.ofNat_ne_top

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A C¹ section supported inside a patch where the background gradient
has a continuous nonzero representative has no variation on the background
critical set, and its partition-weighted conductivity density is integrable. -/
theorem contMDiffOneAtlasSection_subquadratic_admissible_of_support
    {U : Set M} {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f) (hfU : tsupport f ⊆ U)
    (v : ι → ChartPlane → Covector)
    (hvc : ∀ i, ContinuousOn (v i) ((c i).coordinateClosure ∩ (c i).coordinates.symm ⁻¹' U))
    (hnc : ∀ i x, x ∈ (c i).coordinateClosure → (c i).coordinates.symm x ∈ U → v i x ≠ 0)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hgu : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, (c i).coordinates.symm x ∈ U →
      WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x)
    (z : V₂)
    (hz : ∀ i, W1p.value (z.1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
    (∀ i, Integrable (fun x => part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (part.metric i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x)))
      ((a).chartMeasure i)) := by
  intro part
  have hgz := gradient_contMDiffOneAtlasSection_ae c hc horient ENNReal.ofNat_ne_top hf z hz
  constructor
  · intro i
    filter_upwards [hgu i, hgz i, ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hux hzx hx hu₀
    have hxU : (c i).coordinates.symm x ∉ U := by
      intro h
      apply hnc i x ((c i).domain_subset_coordinateClosure (hc i) hx) h
      rw [← hux h, hu₀]
      rfl
    apply WithLp.ofLp_injective
    rw [hzx, surfaceChartCovector_zero_of_notMem_tsupport (c i) f x (fun hs => hxU (hfU hs))]
    rfl
  · intro i
    let d := c i
    let C := d.coordinateClosure
    let K := C ∩ d.coordinates.symm ⁻¹' tsupport f
    let Z (x : ChartPlane) := surfaceChartCovector f d x
    let Q (x : ChartPlane) := part.weighted i x *
      (Z x ⬝ᵥ conductivity p.toReal (g.coeff i x) (v i x) *ᵥ Z x)
    have hC := d.isCompact_coordinateClosure
    have hKC : K ⊆ C := inter_subset_left
    have hK : IsCompact K := hC.of_isClosed_subset
      (d.continuousOn_coordinateClosure_inverse.preimage_isClosed_of_isClosed
        hC.isClosed (isClosed_tsupport f)) hKC
    have hG : ContinuousOn (v i) K := (hvc i).mono (fun _ hx => ⟨hx.1, hfU hx.2⟩)
    have hZ : ContinuousOn Z K := (surfaceChartCovector_continuousOn_c1 f hf d (hc i)).mono hKC
    have hweight : ContinuousOn (part.weighted i) K :=
      (((ρ i).property.continuous.mul hσ).comp_continuousOn
        d.continuousOn_coordinateClosure_inverse).mono hKC
    have hcond : ContinuousOn (fun x => conductivity p.toReal (g.coeff i x) (v i x)) K :=
      continuousOn_conductivity_comp p.toReal ((g.continuousOn i).mono hKC) hG
        (fun x hx => g.posDef i x (hKC hx)) (fun x hx => hnc i x hx.1 (hfU hx.2))
    have hmulVec := (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
      (hcond.prodMk hZ)
    have hdot := (continuous_fst.dotProduct continuous_snd).comp_continuousOn
      (hZ.prodMk hmulVec)
    have hQ : ContinuousOn Q K := hweight.mul hdot
    have hQint : Integrable (K.indicator Q) ((a).chartMeasure i) :=
      ((hQ.integrableOn_compact (μ := volume) hK).integrable_indicator hK.measurableSet).mono_measure
        Measure.restrict_le_self
    apply hQint.congr
    filter_upwards [hgu i, hgz i, ae_restrict_mem d.domain.isOpen.measurableSet] with x hux hzx hx
    change K.indicator Q x = part.weighted i x *
      (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ conductivity p.toReal (g.coeff i x)
        (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ WithLp.ofLp (W1p.gradient (z.1 i) x))
    rw [hzx]
    by_cases hxK : x ∈ K
    · rw [hux (hfU hxK.2)]
      exact indicator_of_mem hxK Q
    · have hxs : d.coordinates.symm x ∉ tsupport f := by
        intro hxs
        exact hxK ⟨d.domain_subset_coordinateClosure (hc i) hx, hxs⟩
      rw [indicator_of_notMem hxK, surfaceChartCovector_zero_of_notMem_tsupport d f x hxs,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiffOneAtlasSection_subquadratic_admissible_of_support
