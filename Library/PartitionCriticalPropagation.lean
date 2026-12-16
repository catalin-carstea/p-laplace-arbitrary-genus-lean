import PartitionEnergy

open MeasureTheory Set TauCeti TopologicalSpace Matrix
open scoped ENNReal BigOperators
namespace PLaplaceGenus.SobolevChartFamily
variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fintype ι] in
set_option maxHeartbeats 1800000 in
/-- On an overlap, gradients of compatible sections vanish simultaneously. -/
theorem gradient_zero_iff_overlap (hpTop : p ≠ ⊤)
    (u : a.compatibleSubmodule hpTop) (i j : ι) :
    ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      W1p.gradient (u.1 i) x = 0 ↔ W1p.gradient (u.1 j) ((a.transition i j).toFun x) = 0 := by
  let φ := a.transition i j
  let v := W1p.restrictL (a.target_le i j) (u.1 j)
  have hc := (a.mem_compatibleSubmodule hpTop u.1).1 u.2 i j
  have htarget := W1p.gradient_restrictL_ae (a.target_le i j) (u.1 j)
  have hdet : ∀ x ∈ (a.overlapSource i j : Set ChartPlane),
      φ.jacobianLower ≤ |(fderiv ℝ φ.toFun x).det| := fun x hx =>
    (φ.jacobian_bound x hx).trans (le_abs_self _)
  have htarget' := ae_comp_of_map_absolutelyContinuous
    (φ.differentiableOn.continuousOn.aemeasurable (a.overlapSource i j).isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume (a.overlapSource i j).isOpen
        φ.differentiableOn φ.injectiveOn φ.mapsTo φ.jacobianLower_pos hdet)) htarget
  have hsource := W1p.gradient_restrictL_ae (a.source_le i j) (u.1 i)
  rw [hc] at hsource
  have hfor := φ.gradient_coordinates hpTop v
  have hback := W1p.gradient_compL_ae φ.toFun hpTop φ.differentiableOn φ.injectiveOn φ.mapsTo
    φ.derivative_bound φ.jacobianLower_pos hdet v
  filter_upwards [htarget', hsource, hfor, hback] with x ht hs hf hb
  change W1p.gradient v (φ.toFun x) = W1p.gradient (u.1 j) (φ.toFun x) at ht
  change W1p.gradient (φ.pullback hpTop v) x = W1p.gradient (u.1 i) x at hs
  change W1p.gradient (φ.pullback hpTop v) x = (fderiv ℝ φ.toFun x).adjoint (W1p.gradient v (φ.toFun x)) at hb
  constructor
  · intro hu
    have hs0 : W1p.gradient (φ.pullback hpTop v) x = 0 := hs.trans hu
    simp only [hs0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hf
    have hv0 : W1p.gradient v (φ.toFun x) = 0 := (WithLp.ofLp_eq_zero _).1 hf
    exact ht ▸ hv0
  · intro hu
    have hv0 : W1p.gradient v (φ.toFun x) = 0 := ht.trans hu
    rw [hv0, map_zero] at hb
    exact hs.symm.trans hb

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Positive original weight and the overlap sum propagate weighted chartwise
critical-set vanishing to the raw gradients on every chart. -/
theorem gradient_zero_propagates (hpTop : p ≠ ⊤) (part : a.WeightedPartition)
    (u w : a.compatibleSubmodule hpTop)
    (hpositive : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 < part.original i x)
    (hlocal : ∀ j, ∀ᵐ y ∂a.chartMeasure j,
      W1p.gradient (u.1 j) y = 0 → part.weighted j y ≠ 0 → W1p.gradient (w.1 j) y = 0) :
    ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      W1p.gradient (u.1 i) x = 0 → W1p.gradient (w.1 i) x = 0 := by
  classical
  intro i
  have hoverlap (j : ι) : ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      W1p.gradient (u.1 i) x = 0 → part.transported i j x ≠ 0 → W1p.gradient (w.1 i) x = 0 := by
    let φ := a.transition i j
    have hdet : ∀ x ∈ (a.overlapSource i j : Set ChartPlane),
        φ.jacobianLower ≤ |(fderiv ℝ φ.toFun x).det| := fun x hx =>
      (φ.jacobian_bound x hx).trans (le_abs_self _)
    have htarget := ae_mono (Measure.restrict_mono_set volume (a.target_le i j)) (hlocal j)
    have htarget' := ae_comp_of_map_absolutelyContinuous
      (φ.differentiableOn.continuousOn.aemeasurable (a.overlapSource i j).isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume (a.overlapSource i j).isOpen
          φ.differentiableOn φ.injectiveOn φ.mapsTo φ.jacobianLower_pos hdet)) htarget
    filter_upwards [a.gradient_zero_iff_overlap hpTop u i j, a.gradient_zero_iff_overlap hpTop w i j,
      part.weight_overlap i j, htarget'] with x hu hw hweight htargetx hu0 hn
    exact hw.mpr (htargetx (hu.mp hu0) (by rw [hweight]; exact hn))
  have hall : ∀ᵐ x ∂a.chartMeasure i, ∀ j, x ∈ a.overlapSource i j →
      W1p.gradient (u.1 i) x = 0 → part.transported i j x ≠ 0 → W1p.gradient (w.1 i) x = 0 := by
    apply Filter.eventually_all.2
    intro j
    exact ae_restrict_of_ae ((ae_restrict_iff' (a.overlapSource i j).isOpen.measurableSet).1 (hoverlap j))
  filter_upwards [hall, part.sum_weight i, hpositive i] with x hx hsum hpos hu0
  have hex : ∃ j, x ∈ a.overlapSource i j ∧ part.transported i j x ≠ 0 := by
    by_contra h
    have hz : ∀ j, (a.overlapSource i j : Set ChartPlane).indicator (part.transported i j) x = 0 := by
      intro j
      by_cases hj : x ∈ a.overlapSource i j
      · have ht : part.transported i j x = 0 := by
          by_contra hn
          exact h ⟨j, hj, hn⟩
        simp [hj, ht]
      · simp [hj]
    have hsum0 : ∑ j, (a.overlapSource i j : Set ChartPlane).indicator (part.transported i j) x = 0 :=
      Finset.sum_eq_zero fun j _ => hz j
    rw [hsum0] at hsum
    linarith
  obtain ⟨j, hj, hn⟩ := hex
  exact hx j hj hu0 hn

#print axioms gradient_zero_iff_overlap
#print axioms gradient_zero_propagates
end PLaplaceGenus.SobolevChartFamily
