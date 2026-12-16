import BoundaryDilationPlacement
import BoundaryHalfPlaneCurrentGreen
import SurfaceChartDualCertificate

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped Manifold ContDiff ENNReal NNReal Topology Gradient InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := ℝ × ℝ

set_option maxHeartbeats 2200000 in
/-- Green's formula only requires continuity up to the face and opposite
partial derivatives on the open half-plane. -/
theorem halfPlane_green_of_separate_derivatives_closed
    (J : Plane → Plane) (H : Plane → ℝ)
    (hJ : ContinuousOn J closedPhysicalHalfPlane) (hH : ContinuousOn H closedPhysicalHalfPlane)
    (hN : ∀ S ⦃T⦄, 0 < T → HasDerivAt (fun t => (J (t, S)).1) (-H (T, S)) T)
    (hT : ∀ S ⦃T⦄, 0 < T → HasDerivAt (fun s => (J (T, s)).2) (H (T, S)) S)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ q, fderiv ℝ φ q (J q) ∂halfPlaneMeasure) = -(∫ S, φ (0, S) * (J (0, S)).1) := by
  let r : Plane → Plane := fun q => (max 0 q.1, q.2)
  let J' := J ∘ r
  let H' := H ∘ r
  have hr : Continuous r := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo r univ closedPhysicalHalfPlane := by
    intro q _
    change 0 ≤ max 0 q.1
    exact le_max_left _ _
  have hJ' : Continuous J' := continuousOn_univ.mp (hJ.comp hr.continuousOn hmaps)
  have hH' : Continuous H' := continuousOn_univ.mp (hH.comp hr.continuousOn hmaps)
  have hEq (q : Plane) (hq : 0 ≤ q.1) : r q = q := by cases q; simp [r, max_eq_right hq]
  have hN' (S : ℝ) ⦃T : ℝ⦄ (hTp : 0 < T) :
      HasDerivAt (fun t => (J' (t, S)).1) (-H' (T, S)) T := by
    change HasDerivAt _ (-H (r (T, S))) T
    rw [hEq (T, S) hTp.le]
    apply (hN S hTp).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hTp] with t ht
    change (J (r (t, S))).1 = (J (t, S)).1
    rw [hEq (t, S) (le_of_lt (show 0 < t from ht))]
  have hT' (S : ℝ) ⦃T : ℝ⦄ (hTp : 0 < T) :
      HasDerivAt (fun s => (J' (T, s)).2) (H' (T, S)) S := by
    simpa only [J', H', Function.comp_def, r, max_eq_right hTp.le] using hT S hTp
  have hG := halfPlane_green_of_separate_derivatives J' H' hJ' hH' hN' hT' φ hφ hφc
  have hpos : ∀ᵐ q ∂halfPlaneMeasure, q.1 ∈ Ioi (0 : ℝ) := by
    change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), q.1 ∈ Ioi (0 : ℝ)
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)
  change (∫ q, fderiv ℝ φ q (J (r q)) ∂halfPlaneMeasure) = _ at hG
  rw [integral_congr_ae (hpos.mono fun q hq =>
    congrArg (fun w => fderiv ℝ φ q (J w)) (hEq q (le_of_lt (show 0 < q.1 from hq))))] at hG
  simpa only [J', Function.comp_def, r, max_self, Prod.fst, Prod.snd] using hG

/-- The planar flux density rescales by ε⁻¹ under the boundary model dilation. -/
def boundaryModelCurrent (J : Plane → Plane) (ε y₀ : ℝ) (q : Plane) : Plane :=
  ε⁻¹ • J (boundaryModelPullback ε y₀ q)

theorem boundaryModelPullback_maps_closed {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ) :
    MapsTo (boundaryModelPullback ε y₀) closedPhysicalHalfPlane closedPhysicalHalfPlane := by
  intro q hq
  change 0 ≤ ε⁻¹ * (q.1 - 0)
  rw [sub_zero]
  exact mul_nonneg (inv_nonneg.mpr hε.le) hq

set_option maxHeartbeats 2000000 in
/-- Dilation and tangential translation preserve the compact model current's
Green identity with the rescaled outward normal density. -/
theorem boundaryModelCurrent_green (J : Plane → Plane) (H : Plane → ℝ)
    (hJ : ContinuousOn J closedPhysicalHalfPlane) (hH : ContinuousOn H closedPhysicalHalfPlane)
    (hN : ∀ S ⦃T⦄, 0 < T → HasDerivAt (fun t => (J (t, S)).1) (-H (T, S)) T)
    (hT : ∀ S ⦃T⦄, 0 < T → HasDerivAt (fun s => (J (T, s)).2) (H (T, S)) S)
    {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ) (φ : Plane → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    (∫ q, fderiv ℝ φ q (boundaryModelCurrent J ε y₀ q) ∂halfPlaneMeasure) =
      ∫ S, (-(boundaryModelCurrent J ε y₀ (0, S)).1) * φ (0, S) := by
  let L := boundaryModelPullback ε y₀
  let J' := boundaryModelCurrent J ε y₀
  let H' := fun q => ε⁻¹ ^ 2 * H (L q)
  have hLc := (contDiff_boundaryModelPullback ε y₀).continuous
  have hJ' : ContinuousOn J' closedPhysicalHalfPlane := by
    change ContinuousOn (ε⁻¹ • (J ∘ L)) closedPhysicalHalfPlane
    exact (hJ.comp hLc.continuousOn (boundaryModelPullback_maps_closed hε y₀)).const_smul _
  have hH' : ContinuousOn H' closedPhysicalHalfPlane :=
    continuousOn_const.mul (hH.comp hLc.continuousOn (boundaryModelPullback_maps_closed hε y₀))
  have hL (x y : ℝ) : L (x, y) = (ε⁻¹ * x, ε⁻¹ * (y - y₀)) := by
    change (ε⁻¹ • ((x - 0), y - y₀)) = _
    rw [sub_zero]
    rfl
  have hN' (S : ℝ) ⦃T : ℝ⦄ (hTp : 0 < T) :
      HasDerivAt (fun t => (J' (t, S)).1) (-H' (T, S)) T := by
    have hT' : 0 < ε⁻¹ * T := mul_pos (inv_pos.mpr hε) hTp
    have h := ((hN (ε⁻¹ * (S - y₀)) hT').comp T ((hasDerivAt_id T).const_mul ε⁻¹)).const_mul ε⁻¹
    have heq : ε⁻¹ * (-H (ε⁻¹ * T, ε⁻¹ * (S - y₀)) * (ε⁻¹ * 1)) = -H' (T, S) := by
      dsimp only [H']
      rw [hL]
      ring
    have hh := h.isLittleO
    rw [heq] at hh
    rw [hasDerivAt_iff_isLittleO]
    simpa only [J', boundaryModelCurrent, Prod.smul_fst, smul_eq_mul,
      show ∀ x y, boundaryModelPullback ε y₀ (x, y) = _ from hL, Function.comp_def, id_eq] using hh
  have hT' (S : ℝ) ⦃T : ℝ⦄ (hTp : 0 < T) :
      HasDerivAt (fun s => (J' (T, s)).2) (H' (T, S)) S := by
    have hT' : 0 < ε⁻¹ * T := mul_pos (inv_pos.mpr hε) hTp
    have harg := ((hasDerivAt_id S).sub_const y₀).const_mul ε⁻¹
    have h := ((hT (ε⁻¹ * (S - y₀)) hT').comp S harg).const_mul ε⁻¹
    have heq : ε⁻¹ * (H (ε⁻¹ * T, ε⁻¹ * (S - y₀)) * (ε⁻¹ * 1)) = H' (T, S) := by
      dsimp only [H']
      rw [hL]
      ring
    have hh := h.isLittleO
    rw [heq] at hh
    rw [hasDerivAt_iff_isLittleO]
    simpa only [J', boundaryModelCurrent, Prod.smul_snd, smul_eq_mul,
      show ∀ x y, boundaryModelPullback ε y₀ (x, y) = _ from hL, Function.comp_def, id_eq] using hh
  rw [halfPlane_green_of_separate_derivatives_closed J' H' hJ' hH' hN' hT' φ hφ hφc]
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun S => by simp [J']; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryModelCurrent_green
