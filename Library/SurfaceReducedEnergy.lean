import SurfaceLiftContinuity
import SurfaceTraceCurrent
import AtlasEnergyContinuity
import ReducedEnergySqueeze

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

include hinner root hroot in
set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the surface Dirichlet minimizer, the reduced energy is continuously
Fréchet differentiable with derivative given by the weak boundary current, and is positively
homogeneous of degree `p.toReal`. -/
theorem exists_surfaceReducedEnergy_hasStrictFDerivAt_and_homogeneous
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E (u : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) x
    ∃ (u : X → V) (Λ : X → X →L[ℝ] ℝ),
      Continuous u ∧ Continuous Λ ∧ (∀ f, T (u f) = f) ∧
      (∀ f v, T v = f → E (u f) ≤ E v) ∧
      (∀ f w, Λ f (T w) = (a).metricFluxIntegral part.metric part.weighted (u f).1 w.1) ∧
      (∀ f, HasStrictFDerivAt (fun k => E (u k)) (Λ f) f) ∧
      ContDiff ℝ 1 (fun f => E (u f)) ∧
      (∀ (s : ℝ), 0 < s → ∀ f, E (u (s • f)) = s ^ p.toReal * E (u f)) := by
  intro part E
  obtain ⟨u, huc, hu, hmin⟩ := exists_continuous_surfaceEnergy_minimizer hp hpTop c hc horient
    hinner root hroot g σ hσ hσpos ρ hρ
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨fields, hG, hw, hfields⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal
    (ENNReal.toReal_pos hp0 hpTop) g σ hσ (fun x => (hσpos x).le) ρ hρ
  let I : V →L[ℝ] (a).Sections (p := p) := ((a).compatibleSubmodule hpTop).subtypeL
  let J (f : X) : V →L[ℝ] ℝ := ((a).fieldFluxL hp hpTop fields (u f).1).comp I
  let Λ (f : X) : X →L[ℝ] ℝ := (J f).comp R
  have hI : Continuous (fun f : X => (u f).1) := I.continuous.comp huc
  have hJ : Continuous J := ((a).continuous_fieldFluxL hp hpTop fields (fun i =>
    SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain)).comp hI
      |>.clm_comp_const I
  have hΛ : Continuous Λ := hJ.clm_comp_const R
  have he (v : V) : (a).fieldEnergy fields v.1 = E v := by
    rw [(a).fieldEnergy_eq_metricEnergy hp0 hpTop fields v.1 part.metric part.weighted hG hw hfields]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_div_assoc _ _ _)
  have hscale (s : ℝ) (hs : 0 < s) (v : V) :
      E (s • v) = s ^ p.toReal * E v := by
    rw [← he (s • v), ← he v, (a).fieldEnergy_eq_gradient hp0 hpTop,
      (a).fieldEnergy_eq_gradient hp0 hpTop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(a).transformedGradient fields (s • v.1) i‖ ^ p.toReal / p.toReal = _
    rw [map_smul]
    change ‖s • (a).transformedGradient fields v.1 i‖ ^ p.toReal / p.toReal = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.mul_rpow hs.le (norm_nonneg _),
      mul_div_assoc]
  have hhom (s : ℝ) (hs : 0 < s) (f : X) :
      E (u (s • f)) = s ^ p.toReal * E (u f) := by
    apply le_antisymm
    · rw [← hscale s hs]
      exact hmin (s • f) (s • u f) (by rw [map_smul, hu])
    · have htrace : T (s⁻¹ • u (s • f)) = f := by
        rw [map_smul, hu, inv_smul_smul₀ hs.ne']
      calc
        s ^ p.toReal * E (u f) ≤ s ^ p.toReal * E (s⁻¹ • u (s • f)) :=
          mul_le_mul_of_nonneg_left (hmin f _ htrace) (Real.rpow_nonneg hs.le _)
        _ = E (u (s • f)) := by rw [← hscale s hs, smul_inv_smul₀ hs.ne']
  have hmetric (f : X) (w : V) :
      J f w = (a).metricFluxIntegral part.metric part.weighted (u f).1 w.1 :=
    (a).fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted
      hG hw hfields (u f).1 w.1
  have hsupport (f : X) (v : V) : J f (v - u f) ≤ E v - E (u f) := by
    rw [← he v, ← he (u f)]
    exact (a).fieldFluxL_apply_le_fieldEnergy_sub hp hpTop fields part.metric part.weighted
      hG hw hfields (u f).1 v.1
  have hkernel (f : X) (w : V) (hw0 : T w = 0) : J f w = 0 := by
    rw [hmetric]
    exact (surfaceTrace_minimal_iff_weak hp hpTop c hc horient g σ hσ hσpos ρ hρ (u f)).mp
      (fun v hv => hmin f v (hv.trans (hu f))) w hw0
  have hpair (f : X) (w : V) : Λ f (T w) =
      (a).metricFluxIntegral part.metric part.weighted (u f).1 w.1 := by
    have htrace : T (R (T w) - w) = 0 := by rw [map_sub, hR, sub_self]
    have hh := hkernel f (R (T w) - w) htrace
    rw [map_sub, sub_eq_zero] at hh
    exact hh.trans (hmetric f w)
  have hder (f : X) : HasStrictFDerivAt (fun k => E (u k)) (Λ f) f :=
    hasStrictFDerivAt_reducedEnergy_of_continuous_support hR hu hΛ.continuousAt hsupport hkernel
  refine ⟨u, Λ, huc, hΛ, hu, hmin, hpair, hder, ?_, hhom⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun f => (hder f).hasFDerivAt.differentiableAt, ?_⟩
  rwa [show fderiv ℝ (fun k => E (u k)) = Λ from funext fun f => (hder f).hasFDerivAt.fderiv]

include hinner root hroot in
set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the surface Dirichlet minimizer, the reduced energy is continuously
Fréchet differentiable with derivative given by the weak boundary current. -/
theorem exists_surfaceReducedEnergy_hasStrictFDerivAt
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E (u : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) x
    ∃ (u : X → V) (Λ : X → X →L[ℝ] ℝ),
      Continuous u ∧ Continuous Λ ∧ (∀ f, T (u f) = f) ∧
      (∀ f v, T v = f → E (u f) ≤ E v) ∧
      (∀ f w, Λ f (T w) = (a).metricFluxIntegral part.metric part.weighted (u f).1 w.1) ∧
      (∀ f, HasStrictFDerivAt (fun k => E (u k)) (Λ f) f) ∧
      ContDiff ℝ 1 (fun f => E (u f)) := by
  intro part E
  obtain ⟨u, Λ, huc, hΛ, hu, hmin, hpair, hder, hC, _⟩ :=
    exists_surfaceReducedEnergy_hasStrictFDerivAt_and_homogeneous hp hpTop c hc horient
      hinner root hroot g σ hσ hσpos ρ hρ
  exact ⟨u, Λ, huc, hΛ, hu, hmin, hpair, hder, hC⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceReducedEnergy_hasStrictFDerivAt

#print axioms PLaplaceGenus.exists_surfaceReducedEnergy_hasStrictFDerivAt_and_homogeneous
