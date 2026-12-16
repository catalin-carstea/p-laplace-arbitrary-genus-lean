import SurfaceHalfPlaneResponse
import SurfaceReducedEuler
import ConductivityCoordinates

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

theorem conductivity_two_eq (G : Mat₂) (v : Covector) :
    conductivity 2 G v = Real.sqrt G.det • G⁻¹ := by
  unfold conductivity
  dsimp only
  rw [sub_self, Real.rpow_zero, mul_one, zero_div, zero_smul, add_zero]

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := 2) one_lt_two two_ne_top

/-- At p=2 the weighted surface conductivity is independent of the
background gradient, even at its critical points. -/
def SurfaceConductivityDensity.ofQuadraticMetric
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) : SurfaceConductivityDensity c where
  coeff i q := σ ((c i).coordinates.symm q) • conductivity 2 (g.coeff i q) 0
  continuousOn i := by
    have hInv : ContinuousOn (fun q => (g.coeff i q)⁻¹) (c i).coordinateClosure := by
      intro q hq
      have hI : ContinuousAt Inv.inv (g.coeff i q) := by
        apply continuousAt_matrix_inv
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (g.posDef i q hq).det_pos.ne'
      exact hI.comp_continuousWithinAt (g.continuousOn i q hq)
    simp_rw [conductivity_two_eq]
    exact (hσ.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse).smul
      ((Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn (g.continuousOn i))).smul hInv)
  posDef i q hq := by
    rw [conductivity_two_eq]
    exact (((g.posDef i q hq).inv).smul (Real.sqrt_pos.2 (g.posDef i q hq).det_pos)).smul (hσpos _)
  change_coordinates i j q hq := by
    let J := ((a).transition i j).jacobianMatrix q
    have hJ : 0 < J.det := by
      change 0 < (((a).transition i j).jacobianMatrix q).det
      rw [((a).transition i j).jacobianMatrix_det]
      exact ((a).transition i j).jacobianLower_pos.trans_le (((a).transition i j).jacobian_bound q hq)
    have hCov := conductivity_change_coordinates 2 J (g.coeff i q) (0 : Covector) hJ
    rw [mulVec_zero] at hCov
    change σ ((c j).coordinates.symm ((c i).coordinateChange (c j) q)) •
      conductivity 2 (g.coeff j ((c i).coordinateChange (c j) q)) 0 =
        J.det⁻¹ • (J * (σ ((c i).coordinates.symm q) • conductivity 2 (g.coeff i q) 0) * Jᵀ)
    rw [symm_coordinateChange_eq hq, g.change_coordinates i j q hq]
    change σ ((c i).coordinates.symm q) • conductivity 2 (J⁻¹ᵀ * g.coeff i q * J⁻¹) 0 = _
    rw [hCov, Matrix.mul_smul, Matrix.smul_mul, smul_comm (σ ((c i).coordinates.symm q))]

omit [Fintype ι] in
theorem SurfaceConductivityDensity.det_ofQuadraticMetric
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (j : ι) (q : ChartPlane) (hq : q ∈ (c j).coordinateClosure) :
    ((SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos).coeff j q).det =
      σ ((c j).coordinates.symm q) ^ 2 := by
  change (σ ((c j).coordinates.symm q) • conductivity 2 (g.coeff j q) 0).det = _
  have hG := (g.posDef j q hq).det_pos
  rw [conductivity_two_eq]
  simp only [det_smul, Fintype.card_fin, det_nonsing_inv, Ring.inverse_eq_inv', Real.sq_sqrt hG.le]
  rw [mul_inv_cancel₀ hG.ne', mul_one]

set_option maxHeartbeats 1900000 in
theorem surfaceDensityFlux_ofQuadraticMetric
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (v w : (a).Sections (p := 2)) :
    let C := SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    surfaceDensityFlux hc horient C ρ v w = (a).metricFluxIntegral part.metric part.weighted v w := by
  intro C part
  unfold surfaceDensityFlux SobolevChartFamily.metricFluxIntegral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  let Vq := WithLp.ofLp (W1p.gradient (v i) q)
  let Wq := WithLp.ofLp (W1p.gradient (w i) q)
  change (ρ i ((c i).coordinates.symm q)) *
      (Wq ⬝ᵥ (σ ((c i).coordinates.symm q) • conductivity 2 (g.coeff i q) 0) *ᵥ Vq) =
    ((ρ i ((c i).coordinates.symm q)) * σ ((c i).coordinates.symm q)) *
      fluxPair (2 : ℝ≥0∞).toReal (g.coeff i q) Vq Wq
  rw [conductivity_two_eq, smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul]
  simp only [fluxPair, ENNReal.toReal_ofNat, sub_self, zero_div, Real.rpow_zero, mul_one, smul_eq_mul, mul_assoc]

section

variable [CompactSpace M] [PreconnectedSpace M]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The linear weak DN map of the quadratic metric conductivity is the
derivative of the actual metric reduced energy at every trace. -/
theorem exists_surfaceQuadraticMetric_linearBoundaryResponse
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let C := SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos
    let E := surfaceReducedEnergy one_lt_two two_ne_top c hc horient g σ ρ hρ
    ∃ (H : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ),
      (∀ f, T (H f) = f) ∧
      (∀ f w, Λ f (T w) = surfaceDensityFlux hc horient C ρ (H f).val w.val) ∧
      (∀ f, Λ f = fderiv ℝ E f) := by
  intro C E
  obtain ⟨H, Λ, hH, hΛ, _, _⟩ := exists_surfaceDensity_linearBoundaryResponse hc horient C g
    hinner root hroot ρ hρ
  refine ⟨H, Λ, hH, hΛ, fun f => ?_⟩
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  have hweak (w : V) (hw : T w = 0) :
      (a).metricFluxIntegral part.metric part.weighted (H f).val w.val = 0 := by
    rw [← surfaceDensityFlux_ofQuadraticMetric hc horient g σ hσ hσpos ρ hρ (H f).val w.val,
      ← hΛ, hw, map_zero]
  apply ContinuousLinearMap.ext
  intro k
  have h := surfaceReducedEnergy_fderiv_eq_flux_of_weak one_lt_two two_ne_top c hc horient
    hinner root hroot g σ hσ hσpos ρ hρ (H f) (H k) hweak
  rw [hH, hH, ← surfaceDensityFlux_ofQuadraticMetric hc horient g σ hσ hσpos ρ hρ, ← hΛ, hH] at h
  exact h.symm

set_option maxHeartbeats 2600000 in
/-- At p=2 the boundary value of the positive scalar weight is determined
by the weak current diagonal. No background noncriticality is needed. -/
theorem surfaceQuadraticMetric_boundary_weight_eq_of_currentDiagonal
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁) (hσP₀ : ∀ x, 0 < σ₀ x) (hσP₁ : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hDN : let E₀ := surfaceReducedEnergy one_lt_two two_ne_top c hc horient g₀ σ₀ ρ hρ
      let E₁ := surfaceReducedEnergy one_lt_two two_ne_top c hc horient g₁ σ₁ ρ hρ
      ∀ f : X, fderiv ℝ E₀ f f = fderiv ℝ E₁ f f)
    (j : ι)
    {y₀ : ℝ} (hy₀ : y₀ ∈ (c j).innerBoundaryWindow) :
    let x₀ := (c j).coordinates.symm (chartProductCoordinates.symm (0, y₀))
    σ₀ x₀ = σ₁ x₀ := by
  intro x₀
  have hE := surfaceReducedEnergy_eq_of_currentDiagonal hc horient one_lt_two two_ne_top hinner root hroot
    g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσP₀ hσP₁ ρ hρ hDN
  obtain ⟨H₀, Λ₀, hH₀, hΛ₀, hDER₀⟩ := exists_surfaceQuadraticMetric_linearBoundaryResponse hc horient
    hinner root hroot g₀ σ₀ hσ₀ hσP₀ ρ hρ
  obtain ⟨H₁, Λ₁, hH₁, hΛ₁, hDER₁⟩ := exists_surfaceQuadraticMetric_linearBoundaryResponse hc horient
    hinner root hroot g₁ σ₁ hσ₁ hσP₁ ρ hρ
  have hΛ : Λ₀ = Λ₁ := by
    apply ContinuousLinearMap.ext
    intro k
    rw [hDER₀, hDER₁, hE]
  have hΛ₁' (f : X) (w : V) : Λ₀ f (T w) =
      surfaceDensityFlux hc horient (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ σ₁ hσ₁ hσP₁)
        ρ (H₁ f).val w.val := by
    rw [hΛ]
    exact hΛ₁ f w
  have hd := surfaceDensity_boundary_det_eq_of_weakDN hc horient
    (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₀ σ₀ hσ₀ hσP₀)
    (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ σ₁ hσ₁ hσP₁)
    g₀ ρ hρ H₀ H₁ Λ₀ hH₀ hH₁ hΛ₀ hΛ₁' j hy₀
  have hq := boundaryModelPoint_mem_coordinateClosure (c j) hy₀
  rw [SurfaceConductivityDensity.det_ofQuadraticMetric hc horient g₀ σ₀ hσ₀ hσP₀ j _ hq,
    SurfaceConductivityDensity.det_ofQuadraticMetric hc horient g₁ σ₁ hσ₁ hσP₁ j _ hq] at hd
  exact (sq_eq_sq₀ (hσP₀ x₀).le (hσP₁ x₀).le).mp hd

end

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceQuadraticMetric_boundary_weight_eq_of_currentDiagonal
