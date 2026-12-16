import SurfaceSingularRectangleData
import SurfaceHalfPlaneEnergyLower

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Gradient BigOperators InnerProductSpace

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top

include hc horient in
set_option maxHeartbeats 4300000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- A continuous chart current supported in the noncritical rectangle
gives a genuine lower Fenchel certificate against the global singular
energy. The rest of the atlas contributes a nonnegative energy, including
on the critical set. -/
theorem surfaceConductivityEnergy_ge_rectangle_current (hp : 1 < p.toReal) (hne₂ : p.toReal ≠ 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    (J : ChartPlane → ChartPlane) (hJ : ContinuousOn J (c j).coordinateClosure)
    (hJzero : ∀ q ∈ (c j).domain, chartProductCoordinates q ∉ r.closedPositive → J q = 0)
    (z : V₂) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q := (a).singularChartDensity hpTop part u
    let A := v.coeff g σ j
    let D := fun q => WithLp.ofLp (J q) ⬝ᵥ (A q)⁻¹ *ᵥ WithLp.ofLp (J q)
    (∀ i, Integrable (Q z i) ((a).chartMeasure i)) →
    Integrable D ((a).chartMeasure j) ∧
      2 * (∫ q, ⟪J q, W1p.gradient (z.val j) q⟫_ℝ ∂(a).chartMeasure j) -
        (∫ q, D q ∂(a).chartMeasure j) ≤ ∑ i, ∫ q, Q z i q ∂(a).chartMeasure i := by
  intro part Q A D hI
  let d := c j
  let e := chartProductCoordinates
  let K : Set ChartPlane := e ⁻¹' r.closedPositive
  let F := fun q => part.original j q * (a).rawConductivityCost hpTop part.metric u z j q
  let P := fun q => ⟪J q, W1p.gradient (z.val j) q⟫_ℝ
  have hKc : IsCompact K := e.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  have hKC : K ⊆ d.coordinateClosure := by
    intro q hq
    have h : e.symm (e q) ∈ d.coordinateClosure := r.inverse_maps_closedPositive_coordinateClosure hq
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hKU : K ⊆ d.coordinates.symm ⁻¹' U := by
    intro q hq
    have h := hU hq
    change d.coordinates.symm (e.symm (e q)) ∈ U at h
    change d.coordinates.symm q ∈ U
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h
  have hApos (q) (hq : q ∈ K) : (A q).PosDef := v.posDef_coeff hp g σ hσpos j q (hKC hq) (hKU hq)
  have hInv : ContinuousOn (fun q => (A q)⁻¹) K :=
    (v.continuousOn_inv_coeff hp g σ hσ hσpos j).mono (fun q hq => ⟨hKC hq, hKU hq⟩)
  have hDC : ContinuousOn D K := by
    have H (i : Fin 2) : ContinuousOn (fun q => WithLp.ofLp (J q) i) K :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp _ _)).comp_continuousOn (hJ.mono hKC)
    simp only [D, dotProduct, mulVec, Fin.sum_univ_two]
    exact ((H 0).mul (((continuous_apply_apply 0 0).comp_continuousOn hInv).mul (H 0) |>.add
      (((continuous_apply_apply 0 1).comp_continuousOn hInv).mul (H 1)))).add
      ((H 1).mul (((continuous_apply_apply 1 0).comp_continuousOn hInv).mul (H 0) |>.add
      (((continuous_apply_apply 1 1).comp_continuousOn hInv).mul (H 1))))
  have hDI : Integrable D ((a).chartMeasure j) := by
    have hD0 : ∀ᵐ q ∂(a).chartMeasure j, K.indicator D q = D q := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) d.domain.isOpen.measurableSet] with q hq
      by_cases hk : q ∈ K
      · exact indicator_of_mem hk D
      · have hJq := hJzero q hq hk
        simp [D, indicator_of_notMem hk, hJq]
    have hDK : Integrable (K.indicator D) volume :=
      (hDC.integrableOn_compact hKc).integrable_indicator hKc.measurableSet
    exact (hDK.mono_measure Measure.restrict_le_self).congr hD0
  have hsub := d.domain_subset_coordinateClosure (hc j)
  have hJC : AEStronglyMeasurable J ((a).chartMeasure j) :=
    (hJ.mono hsub).aestronglyMeasurable d.domain.isOpen.measurableSet
  have hJP : MemLp J 2 ((a).chartMeasure j) :=
    (memLp_two_iff_integrable_sq_norm hJC).2
      (((hJ.norm.pow 2).integrableOn_compact d.isCompact_coordinateClosure).mono_set hsub)
  have hIP : Integrable P ((a).chartMeasure j) := by
    have h := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hJP.toLp J) (W1p.gradient (z.val j))
    refine h.congr ?_
    filter_upwards [hJP.coeFn_toLp] with q hq
    rw [hq]
  have hw (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, 0 ≤ part.weighted i q :=
    Eventually.of_forall fun q => mul_nonneg (ρ.nonneg i _) (hσpos _).le
  have hG (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, (part.metric i q).PosDef := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (c i).domain.isOpen.measurableSet] with q hq
    exact g.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq)
  obtain ⟨hF, hE, _⟩ := (a).chartConductivityCost_le_energy hpTop hp hne₂ part u z hw hG hI j
  have hpt : ∀ᵐ q ∂(a).chartMeasure j, 2 * P q - D q ≤ F q := by
    filter_upwards [v.gradient_ae j, ae_restrict_mem (μ := (volume : Measure ChartPlane))
      d.domain.isOpen.measurableSet] with q hqv hq
    let b := WithLp.ofLp (W1p.gradient (z.val j) q)
    let a₀ := WithLp.ofLp (W1p.gradient (u.val j) q)
    by_cases hk : q ∈ K
    · change 2 * (b ⬝ᵥ WithLp.ofLp (J q)) - D q ≤
        σ (d.coordinates.symm q) * (b ⬝ᵥ conductivity p.toReal (g.coeff j q) a₀ *ᵥ b)
      have hu := hqv (hKU hk)
      have heq : σ (d.coordinates.symm q) * (b ⬝ᵥ conductivity p.toReal (g.coeff j q) a₀ *ᵥ b) =
          b ⬝ᵥ A q *ᵥ b := by
        dsimp only [A, SurfaceNoncriticalPatch.coeff, a₀]
        rw [hu, smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [heq]
      exact quadraticMatrix_fenchel (hApos q hk) b _
    · have hJq := hJzero q hq hk
      have hF0 : 0 ≤ F q := by
        change 0 ≤ σ (d.coordinates.symm q) * (b ⬝ᵥ conductivity p.toReal (g.coeff j q) a₀ *ᵥ b)
        apply mul_nonneg (hσpos _).le
        by_cases hu : a₀ = 0
        · rw [hu, conductivity_zero_of_exponent_ne_two hne₂, zero_mulVec, dotProduct_zero]
        · exact (conductivity_posDef hp (g.posDef j q (hsub hq)) hu).posSemidef.dotProduct_mulVec_nonneg _
      simpa [P, D, hJq] using hF0
  have hle := integral_mono_ae ((hIP.const_mul 2).sub hDI) hF hpt
  change (∫ q, 2 * P q - D q ∂(a).chartMeasure j) ≤ ∫ q, F q ∂(a).chartMeasure j at hle
  rw [integral_sub (hIP.const_mul 2) hDI, integral_const_mul] at hle
  exact ⟨hDI, hle.trans hE⟩

include hc horient in
set_option maxHeartbeats 1400000 in
theorem surfaceSingularEnergy_ge_rectangle_current (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (u : Vp) {U : Set M} (v : SurfaceNoncriticalPatch hc horient hpTop u U)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (hU : MapsTo ((c j).coordinates.symm ∘ chartProductCoordinates.symm) r.closedPositive U)
    (J : ChartPlane → ChartPlane) (hJ : ContinuousOn J (c j).coordinateClosure)
    (hJzero : ∀ q ∈ (c j).domain, chartProductCoordinates q ∉ r.closedPositive → J q = 0)
    (z : V₂) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q := (a).singularChartDensity hpTop part u
    let A := v.coeff g σ j
    let D := fun q => WithLp.ofLp (J q) ⬝ᵥ (A q)⁻¹ *ᵥ WithLp.ofLp (J q)
    (∀ i, Integrable (Q z i) ((a).chartMeasure i)) →
    Integrable D ((a).chartMeasure j) ∧
      2 * (∫ q, ⟪J q, W1p.gradient (z.val j) q⟫_ℝ ∂(a).chartMeasure j) -
        (∫ q, D q ∂(a).chartMeasure j) ≤ ∑ i, ∫ q, Q z i q ∂(a).chartMeasure i :=
  surfaceConductivityEnergy_ge_rectangle_current hc horient hpTop hp (ne_of_lt hp₂)
    u v g σ hσ hσpos ρ hρ j r hU J hJ hJzero z

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceSingularEnergy_ge_rectangle_current
