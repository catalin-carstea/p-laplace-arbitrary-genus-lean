import SurfaceBoundaryFluxUniqueness
import BoundaryDilationPlacement
import FluxVectorContinuity

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

/-- At a purely normal covector, the weighted normal coordinate flux
has the sign of the inward normal component (including the zero case). -/
theorem exists_pos_mul_eq_weightedNormalFlux_of_tangent_zero (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {v : Covector} (hv : v 1 = 0) :
    ∃ k : ℝ, 0 < k ∧ σ * fluxVector p G v 0 = k * v 0 := by
  by_cases h : v = 0
  · exact ⟨1, one_pos, by simp [h, fluxVector]⟩
  let k := σ * (Real.sqrt G.det * lengthSq G v ^ ((p - 2) / 2)) * G⁻¹ 0 0
  have hlength : 0 < lengthSq G v := hG.inv.dotProduct_mulVec_pos h
  have hDiag : 0 < G⁻¹ 0 0 := hG.inv.diag_pos
  have hInv : (G⁻¹ *ᵥ v) 0 = G⁻¹ 0 0 * v 0 := by
    rw [mulVec, dotProduct, Fin.sum_univ_two, hv, mul_zero, add_zero]
  refine ⟨k, mul_pos (mul_pos hσ (mul_pos (Real.sqrt_pos.mpr hG.det_pos) (Real.rpow_pos_of_pos hlength _))) hDiag, ?_⟩
  simp only [k, fluxVector, Pi.smul_apply, smul_eq_mul, hInv, mul_assoc]

/-- With common tangential trace and common weighted normal flux, a
noncritical boundary covector cannot become critical in the comparison.
The straight homotopy has no zero. -/
theorem covector_boundary_homotopy_ne_zero_of_flux_eq (p : ℝ)
    {G₀ G₁ : Mat₂} (hG₀ : G₀.PosDef) (hG₁ : G₁.PosDef)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    {v₀ v₁ : Covector} (h₀ : v₀ ≠ 0) (hT : v₀ 1 = v₁ 1)
    (hN : σ₀ * fluxVector p G₀ v₀ 0 = σ₁ * fluxVector p G₁ v₁ 0)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : (1 - t) • v₀ + t • v₁ ≠ 0 := by
  intro hz
  by_cases hT₀ : v₀ 1 = 0
  · have hT₁ : v₁ 1 = 0 := hT.symm.trans hT₀
    have hv₀ : v₀ 0 ≠ 0 := by
      intro h
      apply h₀
      funext i
      fin_cases i
      · exact h
      · exact hT₀
    obtain ⟨k₀, hk₀, hN₀⟩ := exists_pos_mul_eq_weightedNormalFlux_of_tangent_zero p hG₀ hσ₀ hT₀
    obtain ⟨k₁, hk₁, hN₁⟩ := exists_pos_mul_eq_weightedNormalFlux_of_tangent_zero p hG₁ hσ₁ hT₁
    rw [hN₀, hN₁] at hN
    have he : v₁ 0 = (k₀ / k₁) * v₀ 0 := by
      apply (mul_right_cancel₀ hk₁.ne')
      rw [div_eq_mul_inv]
      calc
        v₁ 0 * k₁ = k₀ * v₀ 0 := (mul_comm _ _).trans hN.symm
        _ = (k₀ * k₁⁻¹ * v₀ 0) * k₁ := by field_simp
    have hA : 0 < (1 - t) + t * (k₀ / k₁) := by
      by_cases ht : t < 1
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg ht₀ (div_pos hk₀ hk₁).le)
      · have ht' : t = 1 := le_antisymm ht₁ (le_of_not_gt ht)
        simpa only [ht', sub_self, one_mul, zero_add] using div_pos hk₀ hk₁
    have h := congrArg (fun w : Covector => w 0) hz
    change (1 - t) * v₀ 0 + t * v₁ 0 = 0 at h
    rw [he, ← mul_assoc, ← add_mul] at h
    exact (mul_ne_zero hA.ne' hv₀) h
  · have h := congrArg (fun w : Covector => w 1) hz
    change (1 - t) * v₀ 1 + t * v₁ 1 = 0 at h
    rw [← hT, ← add_mul, sub_add_cancel, one_mul] at h
    exact hT₀ h

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient (p := p) hp hpTop

include hc horient hp in
set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Apply the verified weak-current readout to transfer noncriticality
along a boundary rectangle, with the common tangential trace supplied in
that chart. It gives the full nonvanishing straight homotopy there. -/
theorem surfaceBoundaryNoncritical_homotopy_of_commonCurrent_on_rectangle
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀P : ∀ x, 0 < σ₀ x) (hσ₁P : ∀ x, 0 < σ₁ x)
    (ρ₀ ρ₁ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ₀ : ρ₀.IsSubordinate (fun i => (c i).source))
    (hρ₁ : ρ₁.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (Λ : X →L[ℝ] ℝ)
    (hΛ₀ : let part := surfaceWeightedPartition c hc horient g₀ σ₀ ρ₀ hρ₀
      ∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u₀.val w.val)
    (hΛ₁ : let part := surfaceWeightedPartition c hc horient g₁ σ₁ ρ₁ hρ₁
      ∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u₁.val w.val)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (v₀ v₁ : ChartPlane → Covector)
    (hv₀ : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₀.val j) q) = v₀ q)
    (hv₁ : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₁.val j) q) = v₁ q)
    (hvc₀ : ContinuousOn v₀ (c j).coordinateClosure)
    (hvc₁ : ContinuousOn v₁ (c j).coordinateClosure)
    (hT : ∀ y ∈ r.face,
      v₀ (chartProductCoordinates.symm (0, y)) 1 = v₁ (chartProductCoordinates.symm (0, y)) 1)
    (hNC : ∀ y ∈ r.face, v₀ (chartProductCoordinates.symm (0, y)) ≠ 0) :
    ∀ y ∈ r.face, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • v₀ (chartProductCoordinates.symm (0, y)) +
        t • v₁ (chartProductCoordinates.symm (0, y)) ≠ 0 := by
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hcont (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
      (v : ChartPlane → Covector) (hv : ContinuousOn v (c j).coordinateClosure) :
      ContinuousOn (surfaceChartFluxVector p.toReal g σ j v) r.closedPositive := by
    let k := chartProductCoordinates.symm
    have hk : MapsTo k r.closedPositive (c j).coordinateClosure := r.inverse_maps_closedPositive_coordinateClosure
    have hf : ContinuousOn (fun q => fluxVector p.toReal (g.coeff j q) (v q)) (c j).coordinateClosure :=
      continuousOn_fluxVector_of_gt_one hpR (g.continuousOn j) hv (g.posDef j)
    have hj := hf.comp k.continuous.continuousOn hk
    have hs := (hσ.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).comp
      k.continuous.continuousOn hk
    exact (hs.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn hj)).prodMk
      (hs.mul ((continuous_apply (1 : Fin 2)).comp_continuousOn hj))
  have hN := surfaceBoundaryCurrent_eq_normalComponent_of_agree_on_rectangle hc horient hp hpTop
    g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ (fun x => (hσ₀P x).le) (fun x => (hσ₁P x).le)
    ρ₀ ρ₁ hρ₀ hρ₁ u₀ u₁ Λ Λ hΛ₀ hΛ₁ j r v₀ v₁ hv₀ hv₁
    (hcont g₀ σ₀ hσ₀ v₀ hvc₀) (hcont g₁ σ₁ hσ₁ v₁ hvc₁) (fun _ _ _ _ _ => rfl)
  intro y hy t ht
  let q := chartProductCoordinates.symm (0, y)
  have hq : q ∈ (c j).coordinateClosure :=
    r.inverse_maps_closedPositive_coordinateClosure ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy⟩
  have hNeq : σ₀ ((c j).coordinates.symm q) * fluxVector p.toReal (g₀.coeff j q) (v₀ q) 0 =
      σ₁ ((c j).coordinates.symm q) * fluxVector p.toReal (g₁.coeff j q) (v₁ q) 0 := by
    exact neg_injective (hN y hy)
  exact covector_boundary_homotopy_ne_zero_of_flux_eq p.toReal (g₀.posDef j q hq) (g₁.posDef j q hq)
    (hσ₀P _) (hσ₁P _) (hNC y hy) (hT y hy) hNeq ht.1 ht.2

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceBoundaryNoncritical_homotopy_of_commonCurrent_on_rectangle
