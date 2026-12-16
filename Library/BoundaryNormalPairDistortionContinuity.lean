import BoundaryChartPairDistortionContinuity
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "EVol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3000000 in
/-- The signed-distortion continuity theorem in the normal/tangential
coordinates of the half-space trace and reflection interface. -/
theorem exists_continuous_boundaryNormalPair_of_distortion
    {O : Opens F} (u v : W1p Vol O 2) {z : F} {r K C : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C) (hBall : closedBall z r ⊆ O)
    (hI : ∀ᵐ x ∂(Vol).restrict (O : Set F),
      boundaryNaturalDistortion K C (W1p.value u x) (W1p.value v x) (W1p.gradient u x) (W1p.gradient v x)) :
    ∃ N : F → F, Continuous N ∧
       (fun x => WithLp.toLp 2 (W1p.value u x, W1p.value v x)) =ᵐ[(Vol).restrict (ball z (r / 2))] N := by
  let i := chartToNormalPlane
  let j := i.toAffineIsometryEquiv
  let Ω : Opens E := ⟨i ⁻¹' (O : Set F), O.isOpen.preimage i.continuous⟩
  have hΩ : (Ω : Set E) = j ⁻¹' (O : Set F) := rfl
  let U := W1p.compAffineIsometryEquivL j hΩ u
  let V := W1p.compAffineIsometryEquivL j hΩ v
  have hMP := i.measurePreserving.restrict_preimage O.isOpen.measurableSet
  have hDist : ∀ᵐ x ∂(EVol).restrict (Ω : Set E),
      boundaryNaturalDistortion K C (W1p.value U x) (W1p.value V x)
        (i (W1p.gradient U x)) (i (W1p.gradient V x)) := by
    filter_upwards [hMP.quasiMeasurePreserving.ae hI,
      W1p.value_compAffineIsometryEquivL_ae j hΩ u, W1p.value_compAffineIsometryEquivL_ae j hΩ v,
      W1p.gradient_compAffineIsometryEquivL_ae j hΩ u, W1p.gradient_compAffineIsometryEquivL_ae j hΩ v]
      with x hx hu hv hgu hgv
    rw [hu, hv, hgu, hgv]
    change boundaryNaturalDistortion K C (W1p.value u (i x)) (W1p.value v (i x))
      (i (i.symm (W1p.gradient u (i x)))) (i (i.symm (W1p.gradient v (i x))))
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hx
  have hBall' : closedBall (i.symm z) r ⊆ Ω := by
    intro x hx
    apply hBall
    rwa [mem_closedBall, ← i.apply_symm_apply z, i.dist_map]
  obtain ⟨N, hN, hEq⟩ := exists_continuous_boundaryChartPair_of_distortion U V hr hBall' hK hC hDist
  have hpull {s : ℝ} : i.symm ⁻¹' ball (i.symm z) s = ball z s := by
    ext x
    change dist (i.symm x) (i.symm z) < s ↔ dist x z < s
    rw [i.symm.dist_map]
  have hMP' := i.symm.measurePreserving.restrict_preimage (measurableSet_ball (x := i.symm z) (ε := r / 2))
  rw [hpull] at hMP'
  have hpull' : ball (i.symm z) (r / 2) ⊆ Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))).trans hBall'
  have hUV :
      (fun x => boundaryPairToChart (W1p.value U x) (W1p.value V x)) =ᵐ[(EVol).restrict (ball (i.symm z) (r / 2))]
      (fun x => boundaryPairToChart (W1p.value u (i x)) (W1p.value v (i x))) := by
    filter_upwards [(W1p.value_compAffineIsometryEquivL_ae j hΩ u).filter_mono
      (ae_mono (Measure.restrict_mono_set EVol hpull')),
      (W1p.value_compAffineIsometryEquivL_ae j hΩ v).filter_mono
      (ae_mono (Measure.restrict_mono_set EVol hpull'))] with x hx hy
    rw [show W1p.value U x = _ from hx, show W1p.value V x = _ from hy]
    rfl
  refine ⟨i ∘ N ∘ i.symm, i.continuous.comp (hN.comp i.symm.continuous), ?_⟩
  filter_upwards [hMP'.quasiMeasurePreserving.ae_eq_comp (hUV.symm.trans hEq)] with x hx
  have hhh := congrArg i hx
  change i (i.symm (WithLp.toLp 2 (W1p.value u (i (i.symm x)), W1p.value v (i (i.symm x))))) =
    i (N (i.symm x)) at hhh
  simpa only [LinearIsometryEquiv.apply_symm_apply, Function.comp_apply] using hhh

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuous_boundaryNormalPair_of_distortion
