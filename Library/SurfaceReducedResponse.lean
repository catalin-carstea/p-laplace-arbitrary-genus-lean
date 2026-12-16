import SurfaceReducedEnergy
import SurfaceSmoothTraceDensity
import HomogeneousResponseDeterminesDerivative

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

/-- The minimal partition-weighted energy in the prescribed trace fiber. -/
noncomputable def surfaceReducedEnergy
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (f : X) : ℝ :=
  let part := surfaceWeightedPartition c hc horient g σ ρ hρ
  let E (u : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
    part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.1 i) x
  sInf (E '' {v | T v = f})

variable [CompactSpace M] [PreconnectedSpace M]
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)

include hinner root hroot in
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The infimum is realized by a minimizing lift, and its derivative is the
weak current paired using the same lift. -/
theorem surfaceReducedEnergy_spec
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let E := surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let bulk (v : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x
    ∃ (u : X → V),
      (∀ f, T (u f) = f) ∧
      (∀ f, E f = bulk (u f)) ∧
      (∀ f v, T v = f → bulk (u f) ≤ bulk v) ∧
      (∀ f, HasStrictFDerivAt E (fderiv ℝ E f) f) ∧
      (∀ f w, fderiv ℝ E f (T w) = (a).metricFluxIntegral part.metric part.weighted (u f).1 w.1) ∧
      ∀ (s : ℝ), 0 < s → ∀ f, E (s • f) = s ^ p.toReal * E f := by
  intro E part bulk
  obtain ⟨u, Λ, _, _, hTu, hmin, hcurrent, hder, _, hscale⟩ :=
    exists_surfaceReducedEnergy_hasStrictFDerivAt_and_homogeneous hp hpTop c hc horient
      hinner root hroot g σ hσ hσpos ρ hρ
  have hE : E = fun f => bulk (u f) := by
    funext f
    change sInf (bulk '' {v | T v = f}) = bulk (u f)
    refine IsLeast.csInf_eq ⟨⟨u f, hTu f, rfl⟩, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact hmin f v hv
  have hEder (f : X) : HasStrictFDerivAt E (Λ f) f := hE ▸ hder f
  refine ⟨u, hTu, congrFun hE, hmin, ?_, ?_, ?_⟩
  · intro f
    rw [(hEder f).hasFDerivAt.fderiv]
    exact hEder f
  · intro f w
    rw [(hEder f).hasFDerivAt.fderiv]
    exact hcurrent f w
  · simpa only [hE] using hscale

include hinner root hroot in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduced derivative gives the flux for any weak solution in its trace
fiber. The full energy on a line through the solution touches the reduced
energy on the corresponding line of traces from above. -/
theorem surfaceReducedEnergy_fderiv_eq_flux_of_weak
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u w : V) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let E := surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ
    (∀ z : V, T z = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 z.1 = 0) →
      fderiv ℝ E (T u) (T w) = (a).metricFluxIntegral part.metric part.weighted u.1 w.1 := by
  intro part E hweak
  let bulk (v : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
    part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.1 i) x
  obtain ⟨v, hTv, hv, hmin, hder, _, _⟩ :=
    surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot g σ hσ hσpos ρ hρ
  have hle (z : V) : E (T z) ≤ bulk z :=
    (hv (T z)).trans_le (hmin (T z) z rfl)
  have hbulk := (surfaceTrace_minimal_iff_weak hp hpTop c hc horient
    g σ hσ hσpos ρ hρ u).mpr hweak
  have htouch : E (T u) = bulk u :=
    le_antisymm (hle u) ((hbulk (v (T u)) (hTv (T u))).trans_eq (hv (T u)).symm)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨fields, hG, hweight, hfields⟩ := exists_surfaceGradientFields_ae c hc horient
    p.toReal (ENNReal.toReal_pos hp0 hpTop) g σ hσ (fun x => (hσpos x).le) ρ hρ
  have he (z : V) : (a).fieldEnergy fields z.1 = bulk z := by
    rw [(a).fieldEnergy_eq_metricEnergy hp0 hpTop fields z.1 part.metric part.weighted hG hweight hfields]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_div_assoc _ _ _)
  have hlineBulk : HasDerivAt (fun t : ℝ => bulk (u + t • w))
      ((a).metricFluxIntegral part.metric part.weighted u.1 w.1) 0 := by
    convert (a).hasDerivAt_fieldEnergy hp hpTop fields part.metric part.weighted hG hweight hfields
      u.1 w.1 using 1
    funext t
    exact (he (u + t • w)).symm
  have hlineTrace : HasDerivAt (fun t : ℝ => T u + t • T w) (T w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T w)).const_add (T u)
  have hlineReduced : HasDerivAt (fun t : ℝ => E (T (u + t • w))) (fderiv ℝ E (T u) (T w)) 0 := by
    have hdiff : HasFDerivAt E (fderiv ℝ E (T u)) (T u + (0 : ℝ) • T w) := by
      simpa only [zero_smul, add_zero] using (hder (T u)).hasFDerivAt
    rw [show (fun t : ℝ => E (T (u + t • w))) = E ∘ (fun t : ℝ => T u + t • T w) by
      funext t
      simp only [Function.comp_apply, map_add, map_smul]]
    exact hdiff.comp_hasDerivAt 0 hlineTrace
  let gap (t : ℝ) := bulk (u + t • w) - E (T (u + t • w))
  have hminimal : IsMinOn gap univ 0 := by
    intro t _
    change gap 0 ≤ gap t
    simpa only [gap, zero_smul, add_zero, htouch, sub_self] using sub_nonneg.mpr (hle (u + t • w))
  have hdiff : HasDerivAt gap
      ((a).metricFluxIntegral part.metric part.weighted u.1 w.1 - fderiv ℝ E (T u) (T w)) 0 := by
    change HasDerivAt ((fun t : ℝ => bulk (u + t • w)) - (fun t : ℝ => E (T (u + t • w)))) _ 0
    exact hlineBulk.sub hlineReduced
  have hz := (hminimal.isLocalMin (by simp : univ ∈ 𝓝 (0 : ℝ))).hasDerivAt_eq_zero hdiff
  exact (sub_eq_zero.mp hz).symm

include hinner root hroot in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- A derivative in the quadratic trace dual gives the reduced-energy second
response when the measured pairing agrees on the perturbation direction. -/
theorem surface_symmetricSecondResponse_of_currentDerivative
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (f k : X)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (k₂ : Q)
    {Λ₂ : ℝ → Q →L[ℝ] ℝ} {D : Q →L[ℝ] ℝ} (hΛ₂ : HasDerivAt Λ₂ D 0) :
    let E := surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ
    (∀ᶠ t in 𝓝 (0 : ℝ), Λ₂ t k₂ = fderiv ℝ E (f + t • k) k) →
    Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 (D k₂)) := by
  intro E hcurrent
  obtain ⟨_, _, _, _, hder, _, _⟩ :=
    surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot g σ hσ hσpos ρ hρ
  let eval : (Q →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ k₂
  have hd : HasDerivAt (fun t => Λ₂ t k₂) (D k₂) 0 :=
    eval.hasFDerivAt.comp_hasDerivAt 0 hΛ₂
  have hagree : (fun t => Λ₂ t k₂) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => fderiv ℝ E (f + t • k) k) := hcurrent
  apply tendsto_symmetricSecondQuotient_of_hasDerivAt
    (g := fun t => fderiv ℝ E (f + t • k) k) ?_ (hd.congr_of_eventuallyEq hagree.symm)
  intro t
  have hline : HasDerivAt (fun s : ℝ => f + s • k) k t := by
    simpa using ((hasDerivAt_id t).smul_const k).const_add f
  exact (hder (f + t • k)).hasFDerivAt.comp_hasDerivAt t hline

include hinner root hroot in
set_option maxHeartbeats 3900000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Equal symmetric second responses on the smooth trace directions determine
the same weak current at the measured trace, including critical backgrounds. -/
theorem surface_current_eq_of_symmetricSecondResponses
    (g₁ g₂ : SurfaceMetricInCharts c) (σ₁ σ₂ : M → ℝ)
    (hσ₁ : Continuous σ₁) (hpos₁ : ∀ x, 0 < σ₁ x)
    (hσ₂ : Continuous σ₂) (hpos₂ : ∀ x, 0 < σ₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : X) (hf : f ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp) :
    let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
    let E₂ := surfaceReducedEnergy hp hpTop c hc horient g₂ σ₂ ρ hρ
    (∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp, ∃ Q : ℝ,
      Tendsto (symmetricSecondQuotient E₁ f k) (𝓝[≠] 0) (𝓝 Q) ∧
      Tendsto (symmetricSecondQuotient E₂ f k) (𝓝[≠] 0) (𝓝 Q)) →
    fderiv ℝ E₁ f = fderiv ℝ E₂ f := by
  intro E₁ E₂ hresponse
  obtain ⟨_, _, _, _, hder₁, _, hscale₁⟩ :=
    surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot g₁ σ₁ hσ₁ hpos₁ ρ hρ
  obtain ⟨_, _, _, _, hder₂, _, hscale₂⟩ :=
    surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot g₂ σ₂ hσ₂ hpos₂ ρ hρ
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  exact strictFDeriv_eq_of_symmetricSecondQuotient hpR.ne' (hder₁ f) (hder₂ f) hscale₁ hscale₂
    (smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (dense_smoothSurfaceTraceSubmodule c hc horient hpTop hp hinner) hf hresponse

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceReducedEnergy_spec
#print axioms PLaplaceGenus.surface_symmetricSecondResponse_of_currentDerivative
#print axioms PLaplaceGenus.surface_current_eq_of_symmetricSecondResponses
#print axioms PLaplaceGenus.surfaceReducedEnergy_fderiv_eq_flux_of_weak
