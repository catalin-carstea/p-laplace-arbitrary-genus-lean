import SurfaceReducedResponse
import SurfaceCanonicalSmoothTraceMinimizerC1
import SurfaceSmoothBoundaryDatumLift
import SurfaceMinimizerCovectorResponse
import SurfaceSuperquadraticResponse

noncomputable section

open Set Function Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff BigOperators InnerProductSpace Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

private theorem eq_projection_of_norm_sq
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {x y : Y}
    (h : ⟪x, y⟫_ℝ = ‖x‖ ^ 2) :
    ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 ∧ (‖y‖ ^ 2 = ‖x‖ ^ 2 ↔ y = x) := by
  have hnorm : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm x y, h]
    ring
  constructor
  · linarith [sq_nonneg ‖y - x‖]
  · constructor
    · intro he
      have hz : ‖y - x‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hz)
    · rintro rfl
      rfl

private theorem closure_traceGradient_eq_translate
    {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : V →L[ℝ] X) (G : V →L[ℝ] Y) (w : V) :
    closure (G '' {v | T v = T w}) = (G w + ·) '' closure (G '' {v | T v = 0}) := by
  have hcoset : G '' {v | T v = T w} = (G w + ·) '' (G '' {v | T v = 0}) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨G (v - w), ⟨v - w, ?_, rfl⟩, ?_⟩
      · change T (v - w) = 0
        rw [map_sub, show T v = T w from hv, sub_self]
      · change G w + G (v - w) = G v
        rw [map_sub, add_comm (G w), sub_add_cancel]
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨w + v, ?_, G.map_add w v⟩
      change T (w + v) = T w
      rw [map_add, show T v = 0 from hv, add_zero]
  rw [hcoset]
  exact ((Homeomorph.addLeft (G w)).image_closure (G '' {v | T v = 0})).symm

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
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
local notation "X" => BoundaryTraceSpace (p := P) c hc
local notation "Y" => PiLp 2 (fun i => SobolevChartFamily.ChartLp a 2 i)

include hp₂ in
set_option maxHeartbeats 10500000 in
set_option synthInstance.maxHeartbeats 270000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the actual canonical background, the superquadratic response is
the square norm of the unique projected gradient in the completed
weighted trace fiber. Every intrinsic smooth boundary direction is read
on its exact trace, with a smooth lift in the requested neighborhood. -/
theorem exists_canonical_superquadratic_secondResponse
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
      let C i x := conductivity p (g₀.coeff i x) (surfaceChartCovector F (c i) x)
      let Q (w : V) := ∑ i, ∫ x, part.weighted i x *
        ((WithLp.ofLp (W1p.gradient (w.1 i) x)) ⬝ᵥ C i x *ᵥ
          (WithLp.ofLp (W1p.gradient (w.1 i) x))) ∂(a).chartMeasure i
      ∃ (G : V →L[ℝ] Y) (proj : X →L[ℝ] Y) (q : QuadraticForm ℝ X),
        (∀ w, ‖G w‖ ^ 2 = Q w) ∧ (∀ k, q k = ‖proj k‖ ^ 2) ∧
        (∀ k, proj k ∈ closure (G '' {w | T w = k})) ∧
        (∀ w, closure (G '' {v | T v = T w}) = (G w + ·) '' closure (G '' {v | T v = 0})) ∧
        (∀ k y, y ∈ closure (G '' {w | T w = k}) →
          q k ≤ ‖y‖ ^ 2 ∧ (‖y‖ ^ 2 = q k ↔ y = proj k)) ∧
        (∀ k, Tendsto (traceBregmanQuotient E (fderiv ℝ E (T z)).toLinearMap (T z) k)
          (𝓝[≠] 0) (𝓝 (q k)) ∧
          Tendsto (symmetricSecondQuotient E (T z) k) (𝓝[≠] 0) (𝓝 (q k))) ∧
        ∀ {U : Set M}, IsOpen U → ∀ {b : Bd M → ℝ},
          ContMDiff (𝓡 1) 𝓘(ℝ) ∞ b → Subtype.val '' tsupport b ⊆ U →
          ∃ (K : M → ℝ) (w : V),
            ContMDiff HS 𝓘(ℝ) ∞ K ∧ tsupport K ⊆ U ∧ (∀ x : Bd M, K x.val = b x) ∧
            (∀ i, (W1p.value (w.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
              K ∘ (c i).coordinates.symm) ∧
            ∀ i, ∀ᵐ y ∂volume.restrict (c i).innerBoundaryWindow,
              (boundaryTraceCoordinatesL (p := P) c hc (T w) i : ℝ → ℝ) y =
                K ((c i).chart.symm (surfaceBoundaryModelPoint y)) := by
  intro g₀ part E bulk
  obtain ⟨u, F, hu, huE, hmin, hweak, hF, hval⟩ :=
    exists_canonicalSmoothTrace_minimizerC1 c hc ho hp hcover root hroot g hσ hσpos ρ hρ hf z hz
  have hp' : 1 < P := ENNReal.one_lt_ofReal.mpr hp
  have hFlux (w : V) : fderiv ℝ E (T z) (T w) =
      (a).metricFluxIntegral part.metric part.weighted u.1 w.1 := by
    rw [← hu]
    exact surfaceReducedEnergy_fderiv_eq_flux_of_weak hp' ENNReal.ofReal_ne_top
      c hc ho hcover root hroot g₀ σ hσ.continuous hσpos ρ hρ u w hweak
  have hgrad := weakSection_closedChartCovectors hc ho ENNReal.ofReal_ne_top u hF hval
  refine ⟨u, F, hu, huE, hmin, hFlux, hF, hval, fun i => (hgrad i).2, ?_⟩
  intro C Q
  have hp₂' : 2 < P := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)).2 hp₂
  have hpR : (P).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hC i : ContinuousOn (C i) (c i).coordinateClosure :=
    continuousOn_conductivity_superquadratic hp₂ (g₀.continuousOn i) (hgrad i).1 (g₀.posDef i)
  have hpos i x (hx : x ∈ (c i).coordinateClosure) : (C i x).PosDef ∨ C i x = 0 :=
    conductivity_posDef_or_zero hp₂ (g₀.posDef i x hx) _
  obtain ⟨fields, hfields⟩ := exists_surfaceWeightedConductivityFields hc ho C hC hpos σ
    hσ.continuous (fun x => (hσpos x).le) ρ
  let hμ (i : ι) : IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  let G : V →L[ℝ] Y := ((a).weightedChartGradient hp₂'.le fields hμ).comp
    ((a).compatibleSubmodule ENNReal.ofReal_ne_top).subtypeL
  let Qfield (w : V) := ∑ i, ∫ x, ‖fields.field i x (W1p.gradient (w.1 i) x)‖ ^ 2 ∂(a).chartMeasure i
  have hfield (w : V) : Qfield w = Q w := by
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with x hx
    exact hfields i x ((c i).domain_subset_coordinateClosure (hc i) hx) _
  have hG (w : V) : ‖G w‖ ^ 2 = Q w :=
    ((a).weightedChartGradient_norm_sq_eq_integral hp₂'.le fields hμ w.1).trans (hfield w)
  obtain ⟨q, proj, hqproj, hproj, hglb, hpair⟩ := exists_surfaceWeightedQuadraticForm hc ho hp'
    ENNReal.ofReal_ne_top hcover hp₂'.le fields
  obtain ⟨q', hglb', hB, hS⟩ := exists_surfaceSuperquadraticSecondVariation hc ho hp'
    ENNReal.ofReal_ne_top hcover root hroot hp₂' g₀ σ hσ.continuous hσpos ρ hρ
    (fun i => surfaceChartCovector F (c i)) (fun i => (hgrad i).1) u (fun i => (hgrad i).2) hweak
  have hqq (k : X) : q' k = q k := by
    have hl : IsGLB (Q '' {w : V | T w = k}) (q' k) := by simpa only [hpR, Q, C, part, surfaceWeightedPartition] using hglb' k
    have hr : IsGLB (Q '' {w : V | T w = k}) (q k) := by
      have hk : IsGLB (Qfield '' {w : V | T w = k}) (q k) := hglb k
      simpa only [hfield] using hk
    exact hl.unique hr
  refine ⟨G, proj, q, hG, hqproj, hproj, closure_traceGradient_eq_translate T G, ?_, ?_, ?_⟩
  · intro k y hy
    have hsubset : G '' {w : V | T w = k} ⊆ {y : Y | ⟪proj k, y⟫_ℝ = q k} := by
      rintro _ ⟨w, hw, rfl⟩
      have hh := hpair w
      change T w = k at hw
      rw [hw] at hh
      exact hh
    have hclosed : IsClosed {y : Y | ⟪proj k, y⟫_ℝ = q k} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hy' := closure_minimal hsubset hclosed hy
    rw [hqproj k]
    exact eq_projection_of_norm_sq (show ⟪proj k, y⟫_ℝ = ‖proj k‖ ^ 2 from hy'.trans (hqproj k))
  · intro k
    have hbk := hB k
    have hsk := hS k
    rw [hu, hqq k] at hbk hsk
    exact ⟨hbk, hsk⟩
  · intro U hU b hb hbU
    obtain ⟨K, hK, hKU, hKb⟩ := exists_smoothBoundaryDatum_lift_supported hb hU hbU
    obtain ⟨w, hw, _⟩ := existsUnique_smoothAtlasSection c hc ho (p := P) ENNReal.ofReal_ne_top hK
    exact ⟨K, w, hK, hKU, hKb, hw,
      surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc ho hp' ENNReal.ofReal_ne_top w
        hK.continuous hw⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_canonical_superquadratic_secondResponse
