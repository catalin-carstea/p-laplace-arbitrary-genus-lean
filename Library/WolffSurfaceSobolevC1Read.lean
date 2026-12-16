import SurfaceSmoothGradients

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient

/-- A common scalar representative with a continuous first jet on the
closed reference charts determines the compatible finite-exponent Sobolev
section, including its exact interior gradient. -/
theorem exists_compatibleSurfaceSobolev_of_closedC1_reads
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (f : M → ℝ) (v : ι → E → E)
    (hf : ∀ i, ContinuousOn (f ∘ (c i).coordinates.symm) (c i).coordinateClosure)
    (hv : ∀ i, ContinuousOn (v i) (c i).coordinateClosure)
    (hC1 : ∀ i, ContDiffOn ℝ 1 (f ∘ (c i).coordinates.symm) (c i).domain)
    (hFirst : ∀ i q, q ∈ (c i).domain → HasGradientAt (f ∘ (c i).coordinates.symm) (v i q) q) :
    ∃ u : (a).compatibleSubmodule hpTop,
      (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      ∀ i, (W1p.gradient (u.val i) : E → E) =ᵐ[(a).chartMeasure i] v i := by
  have hChart (i : ι) : ∃ u : W1p volume (c i).domain p,
      (W1p.value u : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm ∧
      (W1p.gradient u : E → E) =ᵐ[(a).chartMeasure i] v i := by
    have hsub := (c i).domain_subset_coordinateClosure (hc i)
    have hV := (hv i).memLp_restrict_of_subset_isCompact (μ := (volume : Measure E)) (c i).isCompact_coordinateClosure
      (c i).domain.isOpen.measurableSet hsub p
    have hF := (hf i).memLp_restrict_of_subset_isCompact (μ := (volume : Measure E)) (c i).isCompact_coordinateClosure
      (c i).domain.isOpen.measurableSet hsub p
    have hEq : v i =ᵐ[(a).chartMeasure i] ∇ (f ∘ (c i).coordinates.symm) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
        with q hq
      exact (hFirst i q hq).gradient.symm
    obtain ⟨u, hu, hgu⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (hC1 i) hF (hV.ae_eq hEq)
    exact ⟨u, hu, hgu.trans hEq.symm⟩
  choose u hu hug using hChart
  have hCompat : u ∈ (a).compatibleSubmodule hpTop := by
    apply (a).mem_compatibleSubmodule_of_value_overlap hpTop
    intro i j
    have hsrc := ae_mono (Measure.restrict_mono_set volume ((a).source_le i j)) (hu i)
    have htgt := ((a).transition i j).ae_comp
      (ae_mono (Measure.restrict_mono_set volume ((a).target_le i j)) (hu j))
    filter_upwards [hsrc, htgt, ae_restrict_mem (μ := (volume : Measure E))
      ((a).overlapSource i j).isOpen.measurableSet] with q hq hq' ho
    change W1p.value (u i) q = W1p.value (u j) ((c i).coordinateChange (c j) q)
    change W1p.value (u j) ((c i).coordinateChange (c j) q) =
      f ((c j).coordinates.symm ((c i).coordinateChange (c j) q)) at hq'
    rw [symm_coordinateChange_eq ho] at hq'
    exact hq.trans hq'.symm
  exact ⟨⟨u, hCompat⟩, hu, hug⟩

#print axioms exists_compatibleSurfaceSobolev_of_closedC1_reads
end PLaplaceGenus.Wolff
