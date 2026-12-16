import SurfaceCanonicalSuperquadraticSecondResponse
import SurfaceWeightedTraceEnergyUniqueness
import SurfaceBulkProperties
import SurfaceWeightedConductivity
import SurfaceMinimizerCovectorResponse

noncomputable section
set_option linter.unusedSectionVars false

open Set Function Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff BigOperators InnerProductSpace Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) (hp₂ : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "P" => ENNReal.ofReal p
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
local notation "Y" => PiLp 2 (fun i => SobolevChartFamily.ChartLp a 2 i)
local notation "X" => BoundaryTraceSpace (p := P) c hc

include hp hp₂ in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem integrable_superquadratic_density
    (g₀ : SurfaceMetricInCharts c) {σ : M → ℝ} (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (_hρ : ρ.IsSubordinate (fun i => (c i).source))
    {F : M → ℝ} (u : V) (hF : ContMDiff HS 𝓘(ℝ) 1 F)
    (hval : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm) (v : V) (i : ι) :
    Integrable (fun x => (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
        ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
          conductivity p (g₀.coeff i x) (surfaceChartCovector F (c i) x) *ᵥ
          (WithLp.ofLp (W1p.gradient (v.1 i) x)))) ((a).chartMeasure i) := by
  have hgrad := weakSection_closedChartCovectors hc ho ENNReal.ofReal_ne_top u hF hval
  have hp' : 1 < P := ENNReal.one_lt_ofReal.mpr hp
  have hp₂' : 2 < P := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)).2 hp₂
  let C i x := conductivity p (g₀.coeff i x) (surfaceChartCovector F (c i) x)
  have hC i : ContinuousOn (C i) (c i).coordinateClosure :=
    continuousOn_conductivity_superquadratic hp₂ (g₀.continuousOn i) (hgrad i).1 (g₀.posDef i)
  have hpos i x (hx : x ∈ (c i).coordinateClosure) : (C i x).PosDef ∨ C i x = 0 :=
    conductivity_posDef_or_zero hp₂ (g₀.posDef i x hx) _
  obtain ⟨fields, hfields⟩ := exists_surfaceWeightedConductivityFields hc ho C hC hpos σ
    hσ (fun x => (hσpos x).le) ρ
  let hμ (i : ι) : IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  have hW := (Lp.memLp ((a).weightedChartGradient hp₂'.le fields hμ v.1 i)).integrable_norm_rpow
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hW
  refine hW.congr ?_
  filter_upwards [(a).weightedChartGradient_ae hp₂'.le fields hμ v.1 i,
    ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
    with x hx hxd
  rw [hx]
  exact hfields i x ((c i).domain_subset_coordinateClosure (hc i) hxd) _


include hp hp₂ in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
theorem form122_super [Nonempty ↥((𝓡∂ 2).boundary M)]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    {σ : M → ℝ} (hσ : ContMDiff HS 𝓘(ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f) (z u : V)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm)
    (hu : T u = T z)
    (humin : ∀ w : V, T w = T z →
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ u ≤
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ w)
    (k : X) (hk : ∃ w : V, T w = k) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc ho g₀ σ ρ hρ
    let E := surfaceReducedEnergy (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top c hc ho g₀ σ ρ hρ
    let Qs : ℝ := sInf {e | ∃ v : V, T v = k ∧
          (∀ i, Integrable (fun x => part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x)))) ((a).chartMeasure i)) ∧
          e = ∑ i, ∫ x, part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x))) ∂(a).chartMeasure i}
    Tendsto (fun t : ℝ => 2 / t ^ 2 * (E (T z + t • k) - E (T z) - t * fderiv ℝ E (T z) k))
        (𝓝[≠] 0) (𝓝 Qs) ∧
      Tendsto (symmetricSecondQuotient E (T z) k) (𝓝[≠] 0) (𝓝 Qs) := by
  intro g₀ part E Qs
  have hp' : 1 < P := ENNReal.one_lt_ofReal.mpr hp
  obtain ⟨u₀, F, hu₀, huE, hmin₀, hflux, hF, hval, hcov, hrest⟩ :=
    exists_canonical_superquadratic_secondResponse c hc ho hp hp₂ hcover root hroot g hσ hσpos ρ hρ hf z hz
  obtain ⟨G, proj, q, hG, hqproj, hproj, -, hglb, hlim, -⟩ := hrest
  have huu : u = u₀ :=
    eq_of_weightedSurfaceTraceEnergy_minimizers c hc ho hp' ENNReal.ofReal_ne_top hcover root hroot
      g₀ σ hσ.continuous hσpos ρ hρ u u₀ (hu.trans hu₀.symm)
      (fun w hw => humin w (hw.trans hu)) (fun w hw => hmin₀ w (hw.trans hu₀))
  subst huu
  have hcov' (w : V) (i : ι) : ∀ᵐ x ∂(a).chartMeasure i,
      conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) =
        conductivity p (g₀.coeff i x) (surfaceChartCovector F (c i) x) := by
    filter_upwards [hcov i] with x hx
    rw [hx]
  have hGv (w : V) : ‖G w‖ ^ 2 = ∑ i, ∫ x, part.weighted i x *
      ((WithLp.ofLp (W1p.gradient (w.1 i) x)) ⬝ᵥ
        conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
        (WithLp.ofLp (W1p.gradient (w.1 i) x))) ∂(a).chartMeasure i := by
    rw [hG w]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hcov' w i] with x hx
    rw [hx]
  have hint (w : V) (i : ι) : Integrable (fun x => part.weighted i x *
      ((WithLp.ofLp (W1p.gradient (w.1 i) x)) ⬝ᵥ
        conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
        (WithLp.ofLp (W1p.gradient (w.1 i) x)))) ((a).chartMeasure i) := by
    refine (integrable_superquadratic_density c hc ho hp hp₂ g₀ hσ.continuous hσpos ρ hρ u hF hval w i).congr ?_
    filter_upwards [hcov' w i] with x hx
    rw [hx]
    rfl
  have hS : {e | ∃ v : V, T v = k ∧
          (∀ i, Integrable (fun x => part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x)))) ((a).chartMeasure i)) ∧
          e = ∑ i, ∫ x, part.weighted i x *
            ((WithLp.ofLp (W1p.gradient (v.1 i) x)) ⬝ᵥ
              conductivity p (g₀.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
              (WithLp.ofLp (W1p.gradient (v.1 i) x))) ∂(a).chartMeasure i} =
      (fun y : Y => ‖y‖ ^ 2) '' (G '' {w : V | T w = k}) := by
    ext e
    constructor
    · rintro ⟨v, hv, -, rfl⟩
      exact ⟨G v, ⟨v, hv, rfl⟩, (hGv v)⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, hint v, hGv v⟩
  have hQs : Qs = q k := by
    change sInf _ = _
    rw [hS]
    refine IsGLB.csInf_eq ⟨?_, ?_⟩ ?_
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact (hglb k (G v) (subset_closure ⟨v, hv, rfl⟩)).1
    · intro b hb
      have hsub : (fun y : Y => ‖y‖ ^ 2) '' (G '' {w : V | T w = k}) ⊆ Set.Ici b := fun e he => hb he
      have hmem := map_mem_closure (f := fun y : Y => ‖y‖ ^ 2) (by fun_prop) (hproj k)
        (fun y hy => Set.mem_image_of_mem _ hy)
      rw [← hqproj k] at hmem
      exact closure_minimal hsub isClosed_Ici hmem
    · obtain ⟨w, hw⟩ := hk
      exact ⟨_, ⟨G w, ⟨w, hw, rfl⟩, rfl⟩⟩
  rw [hQs]
  exact hlim k

end PLaplaceGenus
