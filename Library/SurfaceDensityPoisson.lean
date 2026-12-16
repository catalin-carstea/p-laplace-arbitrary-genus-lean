import SurfaceDensityBilinear
import SurfaceGradientCoercivity
import HilbertFactoredWeakSolution

noncomputable section

set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Matrix TauCeti TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp

local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
private abbrev QuadraticAtlasHilbert {ι : Type*} [Fintype ι] (A : SobolevChartFamily ι) :=
  PiLp (2 : ℝ≥0∞) (fun i => A.ChartLp 2 i)
local notation "ℋ" => QuadraticAtlasHilbert a

local instance : NormedAddCommGroup ((T).ker →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := (T).ker) (F := ℝ)

private theorem fluxPair_identity_two (v w : ChartPlane) :
    fluxPair 2 1 (WithLp.ofLp v) (WithLp.ofLp w) = ⟪v, w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  norm_num [fluxPair]

private theorem flatFluxL_two_eq_inner {μ : Measure ChartPlane} (v w : Lp ChartPlane 2 μ) :
    flatFluxL oneLT twoFinite v w = ⟪v, w⟫_ℝ := by
  rw [flatFluxL_apply, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun q => fluxPair_identity_two (v q) (w q))

private theorem exists_surfaceDensityHilbertFactor
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    ∃ (A : U →L[ℝ] ℋ) (K : ℝ≥0),
      (∀ v : U, T v = 0 → ‖v‖ ≤ (K : ℝ) * ‖A v‖) ∧
      ∀ u w : U, ⟪A u, A w⟫_ℝ = surfaceDensityFlux hc horient C ρ u.val w.val := by
  let atlas := a
  let g' := C.realizingMetric hc horient g
  obtain ⟨σ, hσ, hσpos, hσco⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  let part := surfaceWeightedPartition c hc horient g' σ ρ hρ
  obtain ⟨fields, hG, hw, hF⟩ := exists_surfaceGradientFields_ae c hc horient (2 : ℝ)
    zero_lt_two g' σ hσ (fun q => (hσpos q).le) ρ hρ
  obtain ⟨coeff, hcoeff, hpositive, hdom⟩ :=
    compact_surface_coefficients c hc g'.coeff g'.continuousOn g'.posDef σ hσ hσpos
  have hdom' (i : ι) : ∀ᵐ q ∂atlas.chartMeasure i, (part.original i q, part.metric i q) ∈ coeff := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hq
    exact hdom i q hq
  have hfactors (i : ι) : ∀ᵐ x ∂atlas.chartMeasure i, fields.field i x =
      energyFactorCLM (2 : ℝ≥0∞).toReal (part.weighted i x) (part.metric i x) := by
    simpa only [ENNReal.toReal_ofNat] using hF i
  obtain ⟨K, hK⟩ := exists_surface_transformedGradient_zeroTrace_bound hc horient oneLT twoFinite
    hcover root hroot part fields hcoeff hpositive hdom' hw hfactors
  let AP := atlas.transformedGradient (p := 2) fields
  let A : U →L[ℝ] ℋ := (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (AP.comp (U).subtypeL)
  have hAcoord (v : U) (i : ι) : A v i = AP v.val i := rfl
  have hbound (v : U) (hv : T v = 0) : ‖v‖ ≤ (K : ℝ) * ‖A v‖ := by
    have hle : ‖AP v.val‖ ≤ ‖A v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (A v))).mpr fun i => by
        rw [← hAcoord v i]
        exact PiLp.norm_apply_le _ _
    exact (hK v hv).trans (mul_le_mul_of_nonneg_left hle K.coe_nonneg)
  have hFlux (u w : U) :
      ⟪A u, A w⟫_ℝ = surfaceDensityFlux hc horient C ρ u.val w.val := by
    rw [← surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσco ρ]
    change ⟪A u, A w⟫_ℝ = atlas.metricFluxIntegral part.metric part.weighted u.val w.val
    rw [← atlas.fieldFluxL_apply_eq_metricFluxIntegral oneLT twoFinite fields
        part.metric part.weighted hG hw hfactors]
    rw [PiLp.inner_apply]
    simp only [hAcoord]
    unfold SobolevChartFamily.fieldFluxL
    simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl (fun i _ => (flatFluxL_two_eq_inner (AP u.val i) (AP w.val i)).symm)
  exact ⟨A, K, hbound, hFlux⟩

set_option maxHeartbeats 12000000 in
/-- Every bounded forcing on zero-trace quadratic sections has a unique weak
conductivity solution. The estimate uses the atlas Sobolev graph norm. -/
theorem existsUnique_surfaceDensity_zeroTracePoisson
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    ∃ K : ℝ≥0, ∀ f : (T).ker →L[ℝ] ℝ,
      ∃ u : (T).ker,
        (∀ w : (T).ker, surfaceDensityFlux hc horient C ρ (u : U).val (w : U).val = f w) ∧
        ‖u‖ ≤ (K : ℝ) ^ 2 * ‖f‖ ∧
        ∀ v : (T).ker,
          (∀ w : (T).ker, surfaceDensityFlux hc horient C ρ (v : U).val (w : U).val = f w) → v = u := by
  obtain ⟨A, K, hbound, hFlux⟩ := exists_surfaceDensityHilbertFactor hc horient C g hcover root hroot ρ hρ
  let : CompleteSpace U := (a).completeSpace_compatibleSubmodule twoFinite
  let B : U → U → ℝ := fun u v => surfaceDensityFlux hc horient C ρ u.val v.val
  exact ⟨K, existsUnique_weakSolution_of_hilbert_factors (T) B A K hbound hFlux⟩

#print axioms existsUnique_surfaceDensity_zeroTracePoisson

end PLaplaceGenus
