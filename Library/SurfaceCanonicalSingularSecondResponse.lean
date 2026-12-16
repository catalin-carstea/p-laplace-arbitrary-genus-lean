import SurfaceReducedResponse
import SurfaceCanonicalSmoothTraceMinimizerC1
import SurfaceSmoothBoundaryDatumLift
import SurfaceMinimizerCovectorResponse
import SurfaceSingularHalfPlaneProjection
import SurfaceSingularQuadraticProjection

noncomputable section

open Set Function Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff BigOperators Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem real_p_lt_two {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) : ENNReal.ofReal p < 2 := by
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0 ≤ p by linarith)).2 hp₂

local notation "a" => toSobolevChartFamily c hc ho
local notation "P" => ENNReal.ofReal p
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a ENNReal.ofReal_ne_top
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a ENNReal.ofNat_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
local notation "T₂" => surfaceBoundaryTraceL c hc ho (p := 2) (by norm_num) ENNReal.ofNat_ne_top
local notation "X" => BoundaryTraceSpace (p := P) c hc

include hp₂ in
set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 260000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the actual canonical background, every intrinsic smooth boundary
direction supported in a noncritical collar has its uniquely attained
singular quadratic response and both reduced response limits. -/
theorem exists_canonical_subquadratic_secondResponse
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f) (z : V)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc ho g₀ σ ρ hρ
    let E := surfaceReducedEnergy (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top c hc ho g₀ σ ρ hρ
    let bulk (v : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x
    ∃ (u : V) (F : M → ℝ), T u = T z ∧ E (T z) = bulk u ∧
      (∀ w : V, T w = T z → bulk u ≤ bulk w) ∧
      (∀ w : V, fderiv ℝ E (T z) (T w) =
        (a).metricFluxIntegral part.metric part.weighted u.1 w.1) ∧
      ContMDiff HS 𝓘(ℝ) 1 F ∧
      (∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
        F ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ q ∂(a).chartMeasure i,
        WithLp.ofLp (W1p.gradient (u.1 i) q) = surfaceChartCovector F (c i) q) ∧
      ∀ {U : Set M}, IsOpen U → (∀ x ∈ U, mfderiv HS 𝓘(ℝ) F x ≠ 0) →
      ∀ {b : Bd M → ℝ}, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ b → Subtype.val '' tsupport b ⊆ U →
        let density := (a).singularChartDensity ENNReal.ofReal_ne_top part u
        let admissible := SurfaceSingularAdmissible hc ho ENNReal.ofReal_ne_top part u
        let Q (w : V₂) := ∑ i, ∫ q, density w i q ∂(a).chartMeasure i
        ∃ (K : M → ℝ) (z₂ w₂ : V₂) (zₚ : V) (k : X) (m : ℝ),
          ContMDiff HS 𝓘(ℝ) ∞ K ∧ tsupport K ⊆ U ∧ (∀ x : Bd M, K x.val = b x) ∧
          (∀ i, (W1p.value (z₂.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
            K ∘ (c i).coordinates.symm) ∧
          (∀ i, (W1p.value (zₚ.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
            K ∘ (c i).coordinates.symm) ∧
          k = T zₚ ∧
          (∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
            (boundaryTraceCoordinatesL (p := P) c hc k i : ℝ → ℝ) y =
              K ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
          admissible w₂ ∧ T₂ w₂ = T₂ z₂ ∧ Q w₂ = m ∧
          (∀ w, admissible w → T₂ w = T₂ z₂ → m ≤ Q w ∧ (Q w = m ↔ w = w₂)) ∧
          Tendsto (traceBregmanQuotient E (fderiv ℝ E (T z)).toLinearMap (T z) k) (𝓝[≠] 0) (𝓝 m) ∧
          Tendsto (symmetricSecondQuotient E (T z) k) (𝓝[≠] 0) (𝓝 m) := by
  intro g₀ part E bulk
  obtain ⟨u, F, hu, huE, hmin, hweak, hF, hval⟩ :=
    exists_canonicalSmoothTrace_minimizerC1 c hc ho hp hcover root hroot g hσ hσpos ρ hρ hf z hz
  have hp' : 1 < P := ENNReal.one_lt_ofReal.mpr hp
  have hFlux (w : V) : fderiv ℝ E (T z) (T w) =
      (a).metricFluxIntegral part.metric part.weighted u.1 w.1 := by
    rw [← hu]
    exact surfaceReducedEnergy_fderiv_eq_flux_of_weak hp' ENNReal.ofReal_ne_top
      c hc ho hcover root hroot g₀ σ hσ.continuous hσpos ρ hρ u w hweak
  have hread := weakSection_closedChartCovectors hc ho ENNReal.ofReal_ne_top u hF hval
  refine ⟨u, F, hu, huE, hmin, hFlux, hF, hval, fun i => (hread i).2, ?_⟩
  intro U hU hnc b hb hbU density admissible Q
  obtain ⟨K, hK, hKU, hKb⟩ := exists_smoothBoundaryDatum_lift_supported hb hU hbU
  obtain ⟨z₂, hz₂, _⟩ := existsUnique_smoothAtlasSection c hc ho (p := 2) ENNReal.ofNat_ne_top hK
  have hz₂A : admissible z₂ :=
    smoothAtlasSection_subquadratic_admissible_of_support c hc ho ENNReal.ofReal_ne_top hK hKU
      (fun i => surfaceChartCovector F (c i))
      (fun i => (hread i).1.mono inter_subset_left)
      (fun i q hq hqU => surfaceChartCovector_ne_zero_at (c i) (hc i) F hq (hnc _ hqU))
      u (fun i => (hread i).2.mono fun _ h _ => h) z₂ hz₂ g₀ σ hσ.continuous ρ hρ
  obtain ⟨R, hR, hbound⟩ := exists_bound_chartMetricGradient hc ho ENNReal.ofReal_ne_top g₀
    (fun i => surfaceChartCovector F (c i)) (fun i => (hread i).1) u (fun i => (hread i).2)
  have hp₂' : P < 2 := real_p_lt_two hp hp₂
  let L : ℝ →L[ℝ] V₂ := (ContinuousLinearMap.id ℝ ℝ).smulRight z₂
  have hL (t : ℝ) : admissible (L t) :=
    SurfaceSingularAdmissible.smul hc ho ENNReal.ofReal_ne_top part u z₂ hz₂A t
  have hL₁ : L (1 : ℝ) = z₂ := one_smul ℝ z₂
  obtain ⟨q, v, hv, hproj⟩ := exists_surfaceSingular_quadraticProjection hc ho hp' hp₂'
    hcover root hroot g₀ σ hσ.continuous hσpos ρ hρ u hR hbound L hL
  let m := q 1
  let S : Set V₂ := {w | T₂ w = T₂ z₂ ∧ admissible w}
  have hproj' (w : V₂) (hwA : admissible w) (hwT : T₂ w = T₂ z₂) :
      m ≤ Q w ∧ (Q w = m ↔ w = v 1) :=
    hproj 1 w hwA (hL₁.symm ▸ hwT)
  have hvT : T₂ (v 1) = T₂ z₂ := hL₁ ▸ (hv 1).2.1
  have hm : IsLeast (Q '' S) m := by
    refine ⟨⟨v 1, ⟨hvT, (hv 1).1⟩, (hv 1).2.2.symm⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hproj' w hw.2 hw.1).1
  let : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let J := (a).compatibleExponent (p := P) (q := 2) ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top hp₂'.le
  let k := T (J z₂)
  obtain ⟨r, hr, hrB, hrS⟩ := exists_surfaceSubquadraticSecondVariation hc ho hp' hp₂'
    hcover root hroot g₀ σ hσ.continuous hσpos ρ hρ u hR hbound hweak z₂ ⟨rfl, hz₂A⟩
  have hr' : IsGLB (Q '' S) r := hr
  have hrm := hr'.unique hm.isGLB
  have hJ (i : ι) : (W1p.value ((J z₂).1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      K ∘ (c i).coordinates.symm :=
    ((a).compatibleExponent_value ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top hp₂'.le z₂ i).trans (hz₂ i)
  exact ⟨K, z₂, v 1, J z₂, k, m, hK, hKU, hKb, hz₂, hJ, rfl,
    surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc ho hp' ENNReal.ofReal_ne_top (J z₂)
      hK.continuous hJ,
    (hv 1).1, hvT, (hv 1).2.2.symm, hproj', hu ▸ hrm ▸ hrB, hu ▸ hrm ▸ hrS⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_canonical_subquadratic_secondResponse
