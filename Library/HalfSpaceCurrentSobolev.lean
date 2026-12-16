import SurfaceSmoothTraceDensity
import HalfSpaceTracePairing
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set Filter Topology TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient InnerProductSpace Distributions

namespace PLaplaceGenus


local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev H := normalHalfSpace (E := ℝ) 0
private noncomputable abbrev ν := (volume : Measure NormalPlane).restrict H

set_option maxHeartbeats 2000000 in
/-- Density of compact smooth restrictions promotes an actual planar Green
pairing for a square-integrable chart current to every half-space Sobolev test. -/
theorem halfSpace_current_pairing_of_smooth_tests
    {J : NormalPlane → NormalPlane} {ψ : ℝ → ℝ}
    (hJ : MemLp J 2 ν) (hψ : MemLp ψ 2 volume)
    (hGreen : ∀ φ : 𝓓((⊤ : Opens NormalPlane), ℝ),
      (∫ q, ⟪J q, ∇ (φ : NormalPlane → ℝ) q⟫_ℝ ∂ν) =
        ∫ y, ψ y * φ (WithLp.toLp 2 (0, y))) :
    ∀ u : W1p volume H 2,
      (∫ q, ⟪J q, W1p.gradient u q⟫_ℝ ∂ν) =
        ∫ y, ψ y * W1p.halfSpaceTrace (by simp) 0 u y := by
  let R : W1p (volume : Measure NormalPlane) ⊤ 2 →L[ℝ] W1p volume H 2 := W1p.restrictL le_top
  let K := W1p.ofTestFunctionₗ (volume : Measure NormalPlane) ⊤ (2 : ℝ≥0∞)
  have hR : Surjective R := fun w =>
    ⟨W1p.extendByReflectionL 0 w, W1p.restrictL_extendByReflectionL 0 w⟩
  have hDense : DenseRange (R ∘ K) := hR.denseRange.comp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure NormalPlane)) (p := 2) (by simp))
    R.continuous
  let F : W1p volume H 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hJ.toLp J)).comp W1p.gradientL
  let G : W1p volume H 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hψ.toLp ψ)).comp (W1p.halfSpaceTrace (by simp) 0)
  have hF (u : W1p volume H 2) : F u = ∫ q, ⟪J q, W1p.gradient u q⟫_ℝ ∂ν := by
    change ⟪hJ.toLp J, W1p.gradient u⟫_ℝ = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp] with q hq
    exact congrArg (fun w : NormalPlane => ⟪w, W1p.gradient u q⟫_ℝ) hq
  have hG (u : W1p volume H 2) : G u = ∫ y, ψ y * W1p.halfSpaceTrace (by simp) 0 u y := by
    change ⟪hψ.toLp ψ, W1p.halfSpaceTrace (by simp) 0 u⟫_ℝ = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with y hy
    rw [hy, real_inner_comm]
    rfl
  intro u
  rw [← hF, ← hG]
  refine hDense.induction_on u (isClosed_eq F.continuous G.continuous) ?_
  intro φ
  let v := R (K φ)
  have hv : W1p.value v =ᵐ[ν] φ :=
    (W1p.value_restrictL_ae le_top (K φ)).trans
      (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure NormalPlane)) (p := 2) φ))
  have hg : W1p.gradient v =ᵐ[ν] fun q => ∇ (φ : NormalPlane → ℝ) q :=
    W1p.gradient_ae_eq_of_contDiffOn v (φ.contDiff.of_le (by simp) |>.contDiffOn) hv
  have ht : W1p.halfSpaceTrace (by simp) 0 v =ᵐ[volume] fun y => φ (WithLp.toLp 2 (0, y)) :=
    W1p.halfSpaceTrace_apply_ae_of_continuousOn (E := ℝ) (u := v) (f := φ) (by simp) 0
      φ.continuous.continuousOn hv
  change F v = G v
  rw [hF, hG, integral_congr_ae (hg.mono fun q hq => congrArg (fun w : NormalPlane => ⟪J q, w⟫_ℝ) hq),
    integral_congr_ae (ht.mono fun y hy => congrArg (fun z : ℝ => ψ y * z) hy)]
  exact hGreen φ

end PLaplaceGenus

#print axioms PLaplaceGenus.halfSpace_current_pairing_of_smooth_tests
