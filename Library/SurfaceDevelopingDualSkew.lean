import SurfaceDevelopingDualPairing

noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators Matrix

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem continuousOn_surfaceDevelopingJacobian
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ContinuousOn (surfaceDevelopingJacobian κ c) c.coordinateClosure := by
  apply continuousOn_pi.2
  intro k
  exact surfaceChartCovector_continuousOn _
    ((EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.contMDiff.comp hκ) c hc

theorem continuousOn_surfaceDevelopingDualChartDerivative
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (k : Fin 2) :
    ContinuousOn (surfaceDevelopingDualChartDerivative κ f c k) c.coordinateClosure := by
  let P := surfaceDevelopingJacobian κ c
  have hP := continuousOn_surfaceDevelopingJacobian κ hκ c hc
  have hInv : ContinuousOn (fun q => (P q)⁻¹) c.coordinateClosure := by
    intro q hq
    have hI : ContinuousAt Inv.inv (P q) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
        κ hκ hImm c hc hq)
    exact hI.comp_continuousWithinAt (hP q hq)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (surfaceChartCovector_continuousOn f hf c hc).domRestrict.dotProduct
    (hInv.domRestrict.matrix_mulVec continuous_const)

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The adapted and original developing area densities differ by the positive
determinant of the relative coframe matrix. -/
theorem surfaceDevelopingAreaDensity_eq_relative_det
    (κ Θ : M → E) (c : RelativelyCompactSurfaceChart M) (q : E)
    (hκ : (surfaceDevelopingJacobian κ c q).det ≠ 0)
    (hpos : 0 < (surfaceDevelopingJacobian Θ c q * (surfaceDevelopingJacobian κ c q)⁻¹).det) :
    surfaceDevelopingAreaDensity Θ c q =
      (surfaceDevelopingJacobian Θ c q * (surfaceDevelopingJacobian κ c q)⁻¹).det *
        surfaceDevelopingAreaDensity κ c q := by
  let A := surfaceDevelopingJacobian κ c q
  let B := surfaceDevelopingJacobian Θ c q
  change |B.det| = (B * A⁻¹).det * |A.det|
  have hBA : B * A⁻¹ * A = B := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hκ), Matrix.mul_one]
  conv_lhs => rw [← hBA, Matrix.det_mul, abs_mul, abs_of_pos hpos]

variable [Fintype ι] [CompactSpace M]
variable (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] [CompactSpace M] in
include hc in
private theorem integrableOn_developingDualIntegrand
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (hg : Continuous g)
    (k : Fin 2) (j : ι) :
    IntegrableOn (fun q =>
      (ρ j ((c j).coordinates.symm q) * surfaceDevelopingAreaDensity κ (c j) q) *
        (g ((c j).coordinates.symm q) * surfaceDevelopingDualChartDerivative κ f (c j) k q))
      ((c j).domain : Set E) := by
  have hS := (c j).domain_subset_coordinateClosure (hc j)
  have hK := (c j).isCompact_coordinateClosure
  have hμ : (volume : Measure E) ((c j).domain : Set E) ≠ ⊤ :=
    ((measure_mono hS).trans_lt hK.measure_lt_top).ne
  have hρj : Continuous (ρ j) := (ContMDiffMap.contMDiff (ρ j)).continuous
  have harea : ContinuousOn (surfaceDevelopingAreaDensity κ (c j)) (c j).coordinateClosure :=
    continuous_abs.comp_continuousOn
      (continuous_id.matrix_det.comp_continuousOn (continuousOn_surfaceDevelopingJacobian κ hκ (c j) (hc j)))
  have hv :=
    ((hρj.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).mul harea).mul
      ((hg.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).mul
        (continuousOn_surfaceDevelopingDualChartDerivative κ hκ hImm hf (c j) (hc j) k))
  exact hv.integrableOn_of_subset_isCompact hK (c j).domain.isOpen.measurableSet hS hμ

include hc horient in
/-- The dual derivatives of a noninjective developing immersion are
skew on compactly supported smooth interior tests in adapted area. -/
theorem surfaceDevelopingDualIntegral_skew
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ (𝓡∂ 2).interior M)
    (k : Fin 2) :
    surfaceDevelopingDualIntegral c κ ρ f g k = -surfaceDevelopingDualIntegral c κ ρ g f k := by
  have hprod : surfaceDevelopingDualIntegral c κ ρ (f * g) (fun _ => 1) k = 0 :=
    surfaceDevelopingDualIntegral_one_eq_zero c hc horient hcover κ hκ hImm hdet ρ hρ
      (hf.mul hg) hfc.mul_right ((tsupport_mul_subset_left (f := f) (g := g)).trans hfs) k
  have hsum : surfaceDevelopingDualIntegral c κ ρ (f * g) (fun _ => 1) k =
      surfaceDevelopingDualIntegral c κ ρ g f k + surfaceDevelopingDualIntegral c κ ρ f g k := by
    unfold surfaceDevelopingDualIntegral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← integral_add (integrableOn_developingDualIntegrand c hc κ hκ hImm ρ hg hf.continuous k j)
      (integrableOn_developingDualIntegrand c hc κ hκ hImm ρ hf hg.continuous k j)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c j).domain.isOpen.measurableSet]
      with q hq
    simp only [one_mul]
    rw [surfaceDevelopingDualChartDerivative_mul κ hf hg (c j) (hc j) k hq, mul_add]
  linarith only [hprod, hsum]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingAreaDensity_eq_relative_det
#print axioms PLaplaceGenus.surfaceDevelopingDualIntegral_skew
