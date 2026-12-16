import AtlasBregmanLimit
import BregmanTraceQuotient
import FiniteQuadraticMinima
import SurfaceReducedResponse
import SurfaceSuperquadraticRelaxation

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a superquadratic surface weak solution with a continuous background
differential, the reduced second variation is the relaxed conductivity form.
The background may have interior critical points. -/
theorem exists_surfaceSuperquadraticSecondVariation
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (h₂ : 2 < p) (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (v : ι → ChartPlane → Covector) (hv : ∀ i, ContinuousOn (v i) (c i).coordinateClosure)
    (u : V) (hgrad : ∀ i, ∀ᵐ x ∂volume.restrict ((c i).domain : Set ChartPlane),
      WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) :
    let E := surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ
    let C (i : ι) (x : ChartPlane) :=
      conductivity p.toReal (g.coeff i x) (v i x)
    let Q (w : V) := ∑ i, ∫ x,
      (ρ i ((c i).coordinates.symm x) * σ ((c i).coordinates.symm x)) *
      ((WithLp.ofLp (W1p.gradient (w.1 i) x)) ⬝ᵥ C i x *ᵥ
        (WithLp.ofLp (W1p.gradient (w.1 i) x))) ∂(a).chartMeasure i
    ∃ q : QuadraticForm ℝ X, (∀ k, IsGLB (Q '' {w | T w = k}) (q k)) ∧
      (∀ k, Tendsto (traceBregmanQuotient E (fderiv ℝ E (T u)).toLinearMap (T u) k)
        (𝓝[≠] 0) (𝓝 (q k))) ∧
      ∀ k, Tendsto (symmetricSecondQuotient E (T u) k) (𝓝[≠] 0) (𝓝 (q k)) := by
  intro E C Q
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  let bulk (w : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
    part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.1 i) x
  let J := (fderiv ℝ E (T u)).toLinearMap
  obtain ⟨lift, hTlift, hlift, hmin, _, _, _⟩ :=
    surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot g σ hσ hσpos ρ hρ
  have hlift' (k : X) : E k = bulk (lift k) := hlift k
  have hle (w : V) : E (T w) ≤ bulk w := (hlift (T w)).trans_le (hmin (T w) w rfl)
  have hu := (surfaceTrace_minimal_iff_weak hp hpTop c hc horient g σ hσ hσpos ρ hρ u).mpr hweak
  have huE : bulk u = E (T u) := le_antisymm
    ((hu (lift (T u)) (hTlift (T u))).trans_eq (hlift (T u)).symm) (hle u)
  have hJ (w : V) : J (T w) = (a).metricFluxIntegral part.metric part.weighted u.1 w.1 :=
    surfaceReducedEnergy_fderiv_eq_flux_of_weak hp hpTop c hc horient hinner root hroot
      g σ hσ hσpos ρ hρ u w hweak
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpR := ENNReal.toReal_pos hp₀ hpTop
  have h₂R : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop h₂
  obtain ⟨fields, hG, hw, hF⟩ := exists_surfaceGradientFields_ae c hc horient p.toReal
    hpR g σ hσ (fun x => (hσpos x).le) ρ hρ
  let D : V →L[ℝ] ∀ i, (a).ChartLp p i :=
    ((a).transformedGradient fields).comp ((a).compatibleSubmodule hpTop).subtypeL
  let F (i : ι) (x : ChartPlane) := energyFactorCLM p.toReal (part.weighted i x) (part.metric i x)
  have hD (w : V) (i : ι) :
      D w i =ᵐ[(a).chartMeasure i] fun x => F i x (W1p.gradient (w.1 i) x) := by
    filter_upwards [hF i, lpFieldMap_ae (fields.field i) (fields.measurable_field i)
      (fields.upper i) (fields.bound i) (W1p.gradient (w.1 i))] with x hx h
    change (lpFieldMap (fields.field i) (fields.measurable_field i) (fields.upper i)
      (fields.bound i) (W1p.gradient (w.1 i)) x) = _
    rw [h, hx]
  have hfield (w : V) : (a).fieldEnergy fields w.1 = bulk w := by
    rw [(a).fieldEnergy_eq_metricEnergy hp₀ hpTop fields w.1 part.metric part.weighted hG hw hF]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_div_assoc _ _ _)
  have hB (w : V) (t : ℝ) : finiteScaledBregman (a).chartMeasure (D u) (D w) t =
      2 / t ^ 2 * (bulk (u + t • w) - bulk u - t * J (T w)) := by
    have h := (a).finiteScaledBregman_eq_fieldEnergy hp hpTop fields u.1 w.1 t
    dsimp only at h
    rw [(a).fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted
      hG hw hF, ← hJ w] at h
    change _ = 2 / t ^ 2 * ((a).fieldEnergy fields (u + t • w).1 -
      (a).fieldEnergy fields u.1 - t * J (T w)) at h
    rwa [hfield, hfield] at h
  have hbounded (i : ι) : ∃ M₀ : ℝ, ∀ᵐ x ∂(a).chartMeasure i, ‖D u i x‖ ≤ M₀ := by
    let A (x : ChartPlane) := F i x (WithLp.toLp 2 (v i x))
    have hwc : ContinuousOn (part.weighted i) (c i).coordinateClosure :=
      ((ρ i).property.continuous.mul hσ).comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    have hFc : ContinuousOn (F i) (c i).coordinateClosure := by
      intro x hx
      exact (continuousAt_energyFactorCLM hpR (g.posDef i x hx)).comp_continuousWithinAt
        (f := fun x => (part.weighted i x, part.metric i x)) ((hwc x hx).prodMk (g.continuousOn i x hx))
    have hvc : ContinuousOn (fun x => WithLp.toLp 2 (v i x)) (c i).coordinateClosure :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn (hv i)
    have hAc : ContinuousOn A (c i).coordinateClosure := hFc.clm_apply hvc
    obtain ⟨M₀, hM₀⟩ := (c i).isCompact_coordinateClosure.bddAbove_image hAc.norm
    refine ⟨M₀, ?_⟩
    filter_upwards [hD u i, hgrad i,
      ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with x hx hgradx hdom
    have hxClosure := (c i).domain_subset_coordinateClosure (hc i) hdom
    rw [hx, ← WithLp.toLp_ofLp 2 (W1p.gradient (u.1 i) x), hgradx]
    exact hM₀ ⟨x, hxClosure, rfl⟩
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hinner
  obtain ⟨q, hQflat, hlim⟩ := exists_tendsto_finiteScaledBregman_minima (a).chartMeasure h₂ hpTop
    (fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain)
    T R hR D (D u) hbounded
  have hQ (w : V) : (∑ i, ∫ x, (WithLp.ofLp (D w i x)) ⬝ᵥ conductivity p.toReal 1
      (WithLp.ofLp (D u i x)) *ᵥ (WithLp.ofLp (D w i x)) ∂(a).chartMeasure i) = Q w := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [hD w i, hD u i, hgrad i, hG i, hw i] with x hwd hud hux hgx hwx
    rw [hwd, hud, ← weighted_conductivity_square_eq_factor h₂R hwx hgx, hux]
    rfl
  have hresponse (k : X) :
      Tendsto (traceBregmanQuotient E J (T u) k) (𝓝[≠] 0) (𝓝 (q k)) := by
    let w (t : ℝ) := t⁻¹ • (lift (T u + t • k) - u)
    have hwTrace {t : ℝ} (ht : t ≠ 0) : T (w t) = k := by
      dsimp [w]
      rw [map_smul, map_sub, hTlift, add_sub_cancel_left, inv_smul_smul₀ ht]
    have hwLift {t : ℝ} (ht : t ≠ 0) : u + t • w t = lift (T u + t • k) := by
      dsimp [w]
      rw [smul_inv_smul₀ ht]
      abel
    have hwEq {t : ℝ} (ht : t ≠ 0) : finiteScaledBregman (a).chartMeasure (D u) (D (w t)) t =
        traceBregmanQuotient E J (T u) k t := by
      rw [hB, hwLift ht, huE, hwTrace ht, ← hlift']
      rfl
    have hpath : ∀ᶠ t in 𝓝[≠] (0 : ℝ), T (w t) = k ∧ ∀ z : V, T z = k →
        finiteScaledBregman (a).chartMeasure (D u) (D (w t)) t ≤
          finiteScaledBregman (a).chartMeasure (D u) (D z) t := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
      refine ⟨hwTrace ht, fun z hz => ?_⟩
      rw [hwEq ht, hB, huE, hz, traceBregmanQuotient, hlift' (T u + t • k)]
      have ht' : T (u + t • z) = T u + t • k := by rw [map_add, map_smul, hz]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right
        (sub_le_sub_right (hmin _ _ ht') _) _) (by positivity)
    apply (hlim k w hpath).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hwEq ht
  refine ⟨q, ?_, hresponse, fun k => tendsto_symmetricSecondQuotient_of_traceBregmanQuotient E J (T u) k (q k) (hresponse k)⟩
  simpa only [hQ] using hQflat

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSuperquadraticSecondVariation
