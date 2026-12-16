import WeakWeightedPChartSubquadraticOffCriticalC3
import SurfaceWeakPChartBeltrami
import TauCeti.Analysis.Sobolev.W1p.Restriction

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric
open scoped Manifold ContDiff ENNReal Topology Distributions Matrix.Norms.Elementwise Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

private theorem one_lt_ennreal_ofReal_of_one_lt_C1 {p : ℝ} (hp : 1 < p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

local notation "a" => toSobolevChartFamily c hc horient

include hc horient in
set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- An actual weak surface solution has a C³ coordinate representative
throughout the noncritical locus of its C¹ representative. -/
theorem surfacePChart_exists_interior_contDiffOn_three_offCritical_subquadratic
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_ennreal_ofReal_of_one_lt_C1 hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (Ω : Opens E) (hΩj : Ω ≤ (c j).domain)
    {z : E} {r : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ Ω)
    (hA : ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) Ω) :
    let U := ball z (r / 512)
    ∃ U₀ : E → ℝ, ContDiffOn ℝ 1 U₀ U ∧
      (W1p.value (u.val j) : E → ℝ) =ᵐ[(Vol).restrict U] U₀ ∧
      (W1p.gradient (u.val j) : E → E) =ᵐ[(Vol).restrict U] ∇ U₀ ∧
      ContDiffOn ℝ 3 U₀ (U ∩ {q | ∇ U₀ q ≠ 0}) := by
  intro U
  let P := ENNReal.ofReal p
  let A := fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)
  have hP : 1 < P := one_lt_ennreal_ofReal_of_one_lt_C1 hp
  have hpR : P.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hΩa : Ω ≤ (a).domain j := hΩj
  let v := W1p.restrictL hΩa (u.val j)
  have hAp (x : E) (hx : x ∈ Ω) : (A x).PosDef :=
    weightedPChartMatrix_posDef p (hσpos _)
      (g.posDef j x ((c j).domain_subset_coordinateClosure (hc j) (hΩj hx)))
  have hv : (W1p.gradient v : E → E) =ᵐ[(Vol).restrict (Ω : Set E)] W1p.gradient (u.val j) :=
    W1p.gradient_restrictL_ae hΩa (u.val j)
  have hvLaw (φ : 𝓓(Ω, ℝ)) : (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient v x))))) = 0 := by
    have h := surfacePChartFlux_weak_divergence_zero hc horient hP ENNReal.ofReal_ne_top
      g σ hσ hσpos ρ hρ u hweak j Ω Ω.isOpen hΩj
      (fun x => WithLp.ofLp (W1p.gradient (u.val j) x)) (Eventually.of_forall fun _ _ => rfl)
      φ φ.contDiff φ.tsupport_subset
    simp only [hpR] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hv] with x hx
    rw [hx]
  obtain ⟨U₀, hU₀, hval, hgrad, hC3⟩ :=
    exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux_subquadratic hp hp₂ hA hAp v hvLaw hr hball
  have hUΩ : U ⊆ Ω := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans hball)
  have hval' : (W1p.value v : E → ℝ) =ᵐ[(Vol).restrict (Ω : Set E)] W1p.value (u.val j) :=
    W1p.value_restrictL_ae hΩa (u.val j)
  have hev : (W1p.value v : E → ℝ) =ᵐ[(Vol).restrict U] W1p.value (u.val j) :=
    ae_mono (Measure.restrict_mono_set _ hUΩ) hval'
  have heg : (W1p.gradient v : E → E) =ᵐ[(Vol).restrict U] W1p.gradient (u.val j) :=
    ae_mono (Measure.restrict_mono_set _ hUΩ) hv
  exact ⟨U₀, hU₀, hev.symm.trans hval, heg.symm.trans hgrad, hC3⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_interior_contDiffOn_three_offCritical_subquadratic
