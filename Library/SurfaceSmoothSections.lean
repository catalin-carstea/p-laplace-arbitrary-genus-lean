import SurfaceInteriorTestTrace

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Gradient

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

set_option maxHeartbeats 1400000 in
/-- A smooth surface function represents a unique compatible Sobolev section
on any finite family of relatively compact charts. -/
theorem existsUnique_smoothAtlasSection
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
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
    let one : W1p volume d.domain p := W1p.const 1
    obtain ⟨hφ, B, hB, hbound⟩ := d.coordinateWeight_contDiffOn_bounds (hc i) hf
    let hφB (q : ChartPlane) (hq : q ∈ d.domain) := (hbound q hq).1
    let hgradB (q : ChartPlane) (hq : q ∈ d.domain) := (hbound q hq).2
    have hone : W1p.value one =ᵐ[volume.restrict (d.domain : Set ChartPlane)] fun _ => 1 := by
      change W1p.value (W1p.const 1) =ᵐ[_] fun _ => 1
      rw [W1p.value_const]
      exact Lp.coeFn_const _ _ _
    refine ⟨W1p.contDiffOnSMul φ hφ hB hφB hgradB one, ?_⟩
    filter_upwards [W1p.value_contDiffOnSMul_ae hφ hB hφB hgradB one, hone] with q hq h1
    change _ = φ q
    rw [hq, h1, smul_eq_mul, mul_one]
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

#print axioms existsUnique_smoothAtlasSection

end PLaplaceGenus.RelativelyCompactSurfaceChart
