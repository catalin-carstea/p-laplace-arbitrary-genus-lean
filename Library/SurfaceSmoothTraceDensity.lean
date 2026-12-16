import SurfaceGlobalBoundaryLift
import SurfaceInnerAmbientCutoff
import SurfaceSectionLocality
import SurfaceSectionPartition
import SurfaceWeightedLocalization
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient Distributions BigOperators
set_option synthInstance.maxHeartbeats 120000

namespace PLaplaceGenus
namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
variable {ι : Type*} [Fintype ι] (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
variable (hpTop : p ≠ ⊤)

/-- A compatible chart section represented by one smooth function. -/
def IsSmoothSurfaceSection
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) : Prop :=
  ∃ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      f ∘ (c i).coordinates.symm

set_option maxHeartbeats 2000000 in
/-- Smooth surface sections form a real submodule. -/
def smoothSurfaceSubmodule :
    Submodule ℝ ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) where
  carrier := {u | IsSmoothSurfaceSection c hc horient hpTop u}
  zero_mem' := by
    refine ⟨0, contMDiff_const, ?_⟩
    intro i
    change ((W1p.value (0 : W1p volume (c i).domain p)) : ChartPlane → ℝ) =ᵐ[_] 0
    rw [← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ p _
  add_mem' := by
    intro u v hu hv
    obtain ⟨f, hf, hfu⟩ := hu
    obtain ⟨g, hg, hgv⟩ := hv
    refine ⟨f + g, hf.add hg, ?_⟩
    intro i
    change ((W1p.value (u.1 i + v.1 i)) : ChartPlane → ℝ) =ᵐ[_] (f + g) ∘ (c i).coordinates.symm
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_add (W1p.value (u.1 i)) (W1p.value (v.1 i)), hfu i, hgv i]
      with q hsum huq hvq
    simpa only [Pi.add_apply, Function.comp_apply, huq, hvq] using hsum
  smul_mem' := by
    intro a u hu
    obtain ⟨f, hf, hfu⟩ := hu
    refine ⟨a • f, ?_, ?_⟩
    · exact (contMDiff_const (c := a)).mul hf
    · intro i
      change ((W1p.value (a • u.1 i)) : ChartPlane → ℝ) =ᵐ[_] (a • f) ∘ (c i).coordinates.symm
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      filter_upwards [Lp.coeFn_smul a (W1p.value (u.1 i)), hfu i] with q hsmul huq
      simpa only [Pi.smul_apply, Function.comp_apply, huq] using hsmul

omit [Fintype ι] in
@[simp]
theorem mem_smoothSurfaceSubmodule
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    u ∈ smoothSurfaceSubmodule c hc horient hpTop ↔
      IsSmoothSurfaceSection c hc horient hpTop u := Iff.rfl

/-- The Sobolev closure of the smooth surface sections. -/
noncomputable def smoothSurfaceClosure :
    Submodule ℝ ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :=
  letI : ContinuousAdd ↥((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :=
    (Submodule.isTopologicalAddGroup ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)).toContinuousAdd
  (smoothSurfaceSubmodule c hc horient hpTop).topologicalClosure

omit [Fintype ι] in
theorem coe_smoothSurfaceClosure :
    (smoothSurfaceClosure c hc horient hpTop :
      Set ((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)) =
      closure {u | IsSmoothSurfaceSection c hc horient hpTop u} := rfl


end RelativelyCompactSurfaceChart
end PLaplaceGenus

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev H := normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Pulling back a half-space representative gives a smooth atlas section when
its weighted representative extends to a globally smooth function. -/
theorem isSmoothSurfaceSection_supported_halfSpaceSection
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) (j : ι)
    {ρ : M → ℝ} (hsupp : tsupport ρ ⊆ (c j).source)
    (G : W1p volume (c j).domain p →L[ℝ] (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (hG : ∀ u i, W1p.value ((G u).1 i) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
      fun q => ρ ((c i).coordinates.symm q) *
        W1p.value u ((c j).coordinates ((c i).coordinates.symm q)))
    (v₀ : W1p volume H p) {g : NormalPlane → ℝ}
    (hg : W1p.value v₀ =ᵐ[volume.restrict (H : Set NormalPlane)] g) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hfval : ∀ x, f x = ρ x * g (chartToNormalPlane ((c j).coordinates x))) :
    IsSmoothSurfaceSection c hc horient hpTop
      (G ((c j).fromNormalHalfSpaceL p v₀)) := by
  let a := toSobolevChartFamily c hc horient
  let d := c j
  let v := d.fromNormalHalfSpaceL p v₀
  refine ⟨f, hf, fun i => ?_⟩
  let e := chartToNormalPlane.toAffineIsometryEquiv
  have hν : MeasurePreserving (⇑e) (volume.restrict (d.domain : Set ChartPlane))
      (volume.restrict (d.normalDomain : Set NormalPlane)) :=
    d.domain_eq_preimage_normalDomain ▸ e.measurePreserving.restrict_preimage
      d.normalDomain.isOpen.measurableSet
  have hv := (d.value_fromNormalHalfSpaceL_ae v₀).trans
    (hν.quasiMeasurePreserving.ae_eq_comp (ae_mono
      (Measure.restrict_mono_set volume d.normalDomain_le)
      hg))
  have htarget := ae_mono (Measure.restrict_mono_set volume (a.target_le i j)) hv
  have hpull := (ae_restrict_iff' (a.overlapSource i j).isOpen.measurableSet).1
    ((a.transition i j).ae_comp htarget)
  filter_upwards [hG v i, ae_restrict_of_ae (s := ((c i).domain : Set ChartPlane)) hpull,
    ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
    with q hq hqp hqd
  change W1p.value ((G v).1 i) q = f ((c i).coordinates.symm q)
  rw [hq, hfval]
  by_cases hw : ρ ((c i).coordinates.symm q) = 0
  · rw [hw, zero_mul, zero_mul]
  · have hxj := hsupp (subset_tsupport _ hw)
    change q ∈ ((c i).domain : Set ChartPlane) at hqd
    rw [← (c i).coordinates_image_source_interior (hc i)] at hqd
    obtain ⟨x, ⟨hxi, hxInt⟩, rfl⟩ := hqd
    have hxC : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxi
    have ho : (c i).coordinates x ∈ a.overlapSource i j := by
      refine ⟨x, ⟨⟨hxi, ?_⟩, hxInt⟩, rfl⟩
      rwa [(c i).coordinates.left_inv hxC] at hxj
    exact congrArg (_ * ·) (hqp ho)

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Smooth global sections are dense in the Sobolev space of a compact
bordered surface covered by the inner chart windows. -/
theorem dense_isSmoothSurfaceSection
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) :
    Dense {u | IsSmoothSurfaceSection c hc horient hpTop u} := by
  classical
  intro u
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_inner_partition c hcover
  have hρout : ρ.IsSubordinate (fun j => (c j).source) :=
    fun j => (hρ j).trans (c j).innerSource_subset_source
  obtain ⟨G, hG, hsum⟩ := exists_supportedAtlasSection_partition c hc horient hpTop ρ hρout
  let C := smoothSurfaceClosure c hc horient hpTop
  change u ∈ C
  rw [← hsum u]
  apply C.sum_mem
  intro j _
  let d := c j
  obtain ⟨χ, hχ, _, hχs, hχone⟩ :=
    d.exists_innerAmbientCutoff (ρ j) (isClosed_tsupport _).isCompact (hρ j)
  let i := chartToNormalPlane
  let ψ : NormalPlane → ℝ := χ ∘ i.symm
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp i.symm.toContinuousLinearEquiv.contDiff
  have hψs : tsupport ψ ⊆ ball (i d.center.val) (d.radius / 2) := by
    intro w hw
    have h := hχs (tsupport_comp_subset_preimage χ i.symm.continuous hw)
    rw [mem_ball, ← i.apply_symm_apply w, i.dist_map]
    exact h
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (hψs.trans ball_subset_closedBall)
  obtain ⟨B, hB, hψB, hgradB⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  let v : W1p volume H p :=
    W1p.contDiffSMulL ψ hψ hB (fun w _ => hψB w) (fun w _ => hgradB w)
      (d.normalLocalizationInnerL p (u.1 j))
  have hψone (x : M) (hx : x ∈ tsupport (ρ j)) :
      ψ (chartToNormalPlane (d.coordinates x)) = 1 := by
    change χ (i.symm (i (d.coordinates x))) = 1
    rw [i.symm_apply_apply]
    exact hχone x hx
  have hw := d.weightedValue_fromNormalHalfSpaceL_contDiffSMulL_ae
    (hc j) (u.1 j) (hρ j) hψ hψone hB hψB hgradB
  have hrec : G j (d.fromNormalHalfSpaceL p v) = G j (u.1 j) :=
    supportedAtlasSection_eq_of_weightedValue_ae c hc horient hpTop j (hρout j) (G j) (hG j) hw
  rw [← hrec]
  let L := (G j).comp (d.fromNormalHalfSpaceL p)
  change L v ∈ C
  let R : W1p (volume : Measure NormalPlane) ⊤ p →L[ℝ] W1p volume H p :=
    W1p.restrictL le_top
  let J := W1p.ofTestFunctionₗ (volume : Measure NormalPlane) ⊤ p
  have hR : Surjective R := fun w =>
    ⟨W1p.extendByReflectionL 0 w, W1p.restrictL_extendByReflectionL 0 w⟩
  have hdense : DenseRange (R ∘ J) :=
    hR.denseRange.comp
      (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure NormalPlane)) hpTop)
      R.continuous
  refine hdense.induction_on v (isClosed_closure.preimage L.continuous) ?_
  intro φ
  apply subset_closure
  change IsSmoothSurfaceSection c hc horient hpTop
    (G j (d.fromNormalHalfSpaceL p (R (J φ))))
  have hv : W1p.value (R (J φ)) =ᵐ[volume.restrict (H : Set NormalPlane)] φ :=
    (W1p.value_restrictL_ae le_top (J φ)).trans
      (ae_restrict_of_ae
        (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure NormalPlane)) (p := p) φ))
  let η : ChartPlane → ℝ := fun q => χ q * φ (i q)
  have hη : ContDiff ℝ ∞ η := hχ.mul (φ.contDiff.comp i.toContinuousLinearEquiv.contDiff)
  have hηs : tsupport η ⊆ ball d.center.val d.radius :=
    tsupport_mul_subset_left.trans (hχs.trans (ball_subset_ball (by linarith [d.radius_pos])))
  let β := d.source.indicator (η ∘ d.coordinates)
  obtain ⟨hβ, _⟩ := d.smooth_subordinate_ambientCutoff (hc j) hη hηs
  let f : M → ℝ := ρ j * β
  refine isSmoothSurfaceSection_supported_halfSpaceSection c hc horient hpTop j (hρout j)
    (G j) (hG j) (R (J φ)) hv (f := f) ((ρ j).contMDiff.mul hβ) ?_
  intro x
  change ρ j x * β x = ρ j x * φ (i (d.coordinates x))
  by_cases hx : ρ j x = 0
  · rw [hx, zero_mul, zero_mul]
  · have hxs := subset_tsupport _ hx
    rw [show β x = η (d.coordinates x) from indicator_of_mem (hρout j hxs) _]
    change ρ j x * (χ (d.coordinates x) * φ (i (d.coordinates x))) = _
    rw [hχone x hxs, one_mul]


variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
variable {ι : Type*} [Fintype ι] (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
variable (hpTop : p ≠ ⊤)


variable (hp : 1 < p)

/-- The boundary traces of Sobolev sections represented by globally smooth
functions form a real linear submodule. -/
noncomputable def smoothSurfaceTraceSubmodule : Submodule ℝ (BoundaryTraceSpace (p := p) c hc) :=
  (smoothSurfaceSubmodule c hc horient hpTop).map
    (surfaceBoundaryTraceL c hc horient hp hpTop).toLinearMap

@[simp]
theorem mem_smoothSurfaceTraceSubmodule (b : BoundaryTraceSpace (p := p) c hc) :
    b ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp ↔
      ∃ u, IsSmoothSurfaceSection c hc horient hpTop u ∧
        surfaceBoundaryTraceL c hc horient hp hpTop u = b :=
  Iff.rfl

set_option maxHeartbeats 1600000 in
/-- Smooth traces are dense in the canonical boundary trace space. -/
theorem dense_smoothSurfaceTraceSubmodule [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) :
    Dense (smoothSurfaceTraceSubmodule c hc horient hpTop hp :
      Set (BoundaryTraceSpace (p := p) c hc)) := by
  let T := surfaceBoundaryTraceL c hc horient hp hpTop
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hcover
  have hT : Surjective T := hR.surjective
  change Dense (T '' {u | IsSmoothSurfaceSection c hc horient hpTop u})
  exact hT.denseRange.dense_image T.continuous (dense_isSmoothSurfaceSection c hc horient hcover hpTop)

#print axioms isSmoothSurfaceSection_supported_halfSpaceSection
#print axioms dense_isSmoothSurfaceSection
#print axioms dense_smoothSurfaceTraceSubmodule

end PLaplaceGenus.RelativelyCompactSurfaceChart
