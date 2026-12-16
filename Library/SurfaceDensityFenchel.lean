import SurfaceDensityLowerBridge

open Set Filter MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem quadraticMatrix_fenchel {A : Mat₂} (hA : A.PosDef) (v J : Fin 2 → ℝ) :
    2 * (v ⬝ᵥ J) - J ⬝ᵥ A⁻¹ *ᵥ J ≤ v ⬝ᵥ A *ᵥ v := by
  let z := A⁻¹ *ᵥ J
  have hAz : A *ᵥ z = J := by
    rw [show z = A⁻¹ *ᵥ J from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have hAt : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using (show Aᴴ = A from hA.isHermitian)
  have hc : z ⬝ᵥ A *ᵥ v = v ⬝ᵥ J := by
    calc
      _ = z ᵥ* A ⬝ᵥ v := dotProduct_mulVec z A v
      _ = (A *ᵥ z) ⬝ᵥ v := by rw [← vecMul_transpose, hAt]
      _ = _ := by rw [hAz, dotProduct_comm]
  have hP := hA.posSemidef.dotProduct_mulVec_nonneg (v - z)
  change 0 ≤ (v - z) ⬝ᵥ A *ᵥ (v - z) at hP
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hAz, hc, dotProduct_comm z J] at hP
  linarith

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a (by simp)

include hc horient in
set_option maxHeartbeats 2200000 in
/-- The variable surface energy bounds the Fenchel certificate from any
chart current continuous on its trimmed closure. -/
theorem surfaceDensityFlux_ge_chart_current
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (J : ChartPlane → ChartPlane) (hJ : ContinuousOn J (c j).coordinateClosure) (w : V) :
    let D := fun q => (WithLp.ofLp (J q)) ⬝ᵥ (C.coeff j q)⁻¹ *ᵥ (WithLp.ofLp (J q))
    Integrable D ((a).chartMeasure j) ∧
      2 * (∫ q, ⟪J q, W1p.gradient (w.val j) q⟫_ℝ ∂(a).chartMeasure j) -
        (∫ q, D q ∂(a).chartMeasure j) ≤ surfaceDensityFlux hc horient C ρ w.val w.val := by
  intro D
  let v := fun q => W1p.gradient (w.val j) q
  let F := fun q => WithLp.ofLp (v q) ⬝ᵥ C.coeff j q *ᵥ WithLp.ofLp (v q)
  let P := fun q => ⟪J q, v q⟫_ℝ
  obtain ⟨hF, hE⟩ := surfaceDensityFlux_chart_energy_le hc horient C g ρ hρ w j
  have hsub := (c j).domain_subset_coordinateClosure (hc j)
  have hK := (c j).isCompact_coordinateClosure
  have hJC : AEStronglyMeasurable J ((a).chartMeasure j) := (hJ.mono hsub).aestronglyMeasurable (c j).domain.isOpen.measurableSet
  have hJP : MemLp J 2 ((a).chartMeasure j) :=
    (memLp_two_iff_integrable_sq_norm hJC).2 (((hJ.norm.pow 2).integrableOn_compact hK).mono_set hsub)
  have hIP : Integrable P ((a).chartMeasure j) := by
    have h := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hJP.toLp J) (W1p.gradient (w.val j))
    refine h.congr ?_
    filter_upwards [hJP.coeFn_toLp] with q hq
    rw [hq]
  have hInv : ContinuousOn (fun q => (C.coeff j q)⁻¹) (c j).coordinateClosure := by
    intro q hq
    have hI : ContinuousAt Inv.inv (C.coeff j q) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (C.posDef j q hq).det_pos.ne'
    exact hI.comp_continuousWithinAt (C.continuousOn j q hq)
  have hDC : ContinuousOn D (c j).coordinateClosure := by
    have H (i : Fin 2) : ContinuousOn (fun q => WithLp.ofLp (J q) i) (c j).coordinateClosure :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp _ _)).comp_continuousOn hJ
    simp only [D, dotProduct, mulVec, Fin.sum_univ_two]
    exact ((H 0).mul (((continuous_apply_apply 0 0).comp_continuousOn hInv).mul (H 0) |>.add
      (((continuous_apply_apply 0 1).comp_continuousOn hInv).mul (H 1)))).add
      ((H 1).mul (((continuous_apply_apply 1 0).comp_continuousOn hInv).mul (H 0) |>.add
      (((continuous_apply_apply 1 1).comp_continuousOn hInv).mul (H 1))))
  have hID : Integrable D ((a).chartMeasure j) := (hDC.integrableOn_compact hK).mono_set hsub
  refine ⟨hID, ?_⟩
  have hpt : ∀ᵐ q ∂(a).chartMeasure j, 2 * P q - D q ≤ F q := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c j).domain.isOpen.measurableSet]
      with q hq
    change 2 * (WithLp.ofLp (v q) ⬝ᵥ WithLp.ofLp (J q)) - D q ≤ F q
    exact quadraticMatrix_fenchel (C.posDef j q (hsub hq)) _ _
  have h := integral_mono_ae ((hIP.const_mul 2).sub hID) hF hpt
  change (∫ q, 2 * P q - D q ∂(a).chartMeasure j) ≤ ∫ q, F q ∂(a).chartMeasure j at h
  rw [integral_sub (hIP.const_mul 2) hID, integral_const_mul] at h
  exact h.trans hE

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensityFlux_ge_chart_current
