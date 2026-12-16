import ChartWeakWirtingerTransport
import WeakBeltramiSimilarity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 2800000 in
/-- Transport the actual W¹² chart differential to the ordered
complex plane and remove its bounded measurable zeroth-order term.
The resulting continuous conjugated gradient has exactly the
original zeros and satisfies the homogeneous weak Beltrami system. -/
theorem exists_chartWeakBeltrami_gauge_with_memLp
    {Ω : Opens E} (u v : ChartW12 Ω) {F μ α : E → ℂ}
    (hF : ContinuousOn F Ω)
    (hFae : weakChartComplexField u v =ᵐ[(volume : Measure E).restrict (Ω : Set E)] F)
    (hμ : Measurable μ) (hα : Measurable α)
    {x : E} {r : ℝ} (hΩr : (Ω : Set E) ⊆ closedBall x r)
    {k d : ℝ≥0} (hk : k < 1)
    (he : ∀ᵐ q ∂(volume : Measure E).restrict (Ω : Set E),
      ‖μ q‖ ≤ (k : ℝ) ∧ ‖α q‖ ≤ (d : ℝ) ∧ weakChartWirtingerBarZ u v q =
        μ q * weakChartWirtingerZ u v q + α q * weakChartComplexField u v q) :
    ∃ S A : ℂ → ℂ, Continuous S ∧
      (∀ z, Complex.exp (-S z) * F (chartComplexIso.symm z) = 0 ↔ F (chartComplexIso.symm z) = 0) ∧
      HasWeakFDerivOn (volume : Measure ℂ) (chartComplexOpens Ω)
        (fun z => Complex.exp (-S z) * F (chartComplexIso.symm z))
        (fun z => wirtingerPartsCLM (A z) (μ (chartComplexIso.symm z) * A z)) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ chartComplexOpens Ω →
        MemLp A 2 ((volume : Measure ℂ).restrict K) := by
  let W := chartComplexOpens Ω
  let T := chartComplexIso.symm
  let a := weakChartWirtingerZ u v ∘ T
  let b := weakChartWirtingerBarZ u v ∘ T
  have hT : MeasurePreserving T ((volume : Measure ℂ).restrict (W : Set ℂ))
      ((volume : Measure E).restrict (Ω : Set E)) := measurePreserving_chartComplexIso_symm Ω
  have hW : MapsTo T W Ω := fun _ hz => hz
  have hFc : ContinuousOn (F ∘ T) W := hF.comp T.continuous.continuousOn hW
  have hA := hT.quasiMeasurePreserving.ae hFae
  have hFD : HasWeakFDerivOn (volume : Measure ℂ) W (F ∘ T) (fun z => wirtingerPartsCLM (a z) (b z)) :=
    (hasWeakFDerivOn_weakChartComplexField_comp_chartComplexIso u v).congr_ae hA
  have hWR : (W : Set ℂ) ⊆ closedBall (chartComplexIso x) r := by
    intro z hz
    have h := hΩr (hW hz)
    change dist (T z) x ≤ r at h
    exact (show dist z (chartComplexIso x) ≤ r by
      rw [← T.isometry.dist_eq, show T (chartComplexIso x) = x from chartComplexIso.symm_apply_apply x]
      exact h)
  obtain ⟨ha, hb⟩ := memLp_transported_weakChartWirtinger u v
  have heT := hT.quasiMeasurePreserving.ae he
  have hco : ∀ᵐ z ∂(volume : Measure ℂ).restrict (W : Set ℂ),
      ‖(μ ∘ T) z‖ ≤ (k : ℝ) ∧ ‖(α ∘ T) z‖ ≤ (d : ℝ) :=
    heT.mono (fun _ q => ⟨q.1, q.2.1⟩)
  have hEq : ∀ᵐ z ∂(volume : Measure ℂ).restrict (W : Set ℂ),
      b z = (μ ∘ T) z * a z + (α ∘ T) z * (F ∘ T) z := by
    filter_upwards [heT, hA] with z hq hq'
    exact hq.2.2.trans (congrArg (fun t => μ (T z) * a z + α (T z) * t) hq')
  obtain ⟨S, A, hS, hD, hAL⟩ := exists_continuous_weakBeltrami_gauge_with_memLp
    hWR hFc (hμ.comp T.continuous.measurable) (hα.comp T.continuous.measurable)
    hk hco hFD ha hb hEq
  exact ⟨S, A, hS, fun z => mul_eq_zero_iff_left (Complex.exp_ne_zero _), hD, hAL⟩
set_option maxHeartbeats 2800000 in
/-- Transport the actual W¹² chart differential to the ordered
complex plane and remove its bounded measurable zeroth-order term.
The resulting continuous conjugated gradient has exactly the
original zeros and satisfies the homogeneous weak Beltrami system. -/
theorem exists_chartWeakBeltrami_gauge
    {Ω : Opens E} (u v : ChartW12 Ω) {F μ α : E → ℂ}
    (hF : ContinuousOn F Ω)
    (hFae : weakChartComplexField u v =ᵐ[(volume : Measure E).restrict (Ω : Set E)] F)
    (hμ : Measurable μ) (hα : Measurable α)
    {x : E} {r : ℝ} (hΩr : (Ω : Set E) ⊆ closedBall x r)
    {k d : ℝ≥0} (hk : k < 1)
    (he : ∀ᵐ q ∂(volume : Measure E).restrict (Ω : Set E),
      ‖μ q‖ ≤ (k : ℝ) ∧ ‖α q‖ ≤ (d : ℝ) ∧ weakChartWirtingerBarZ u v q =
        μ q * weakChartWirtingerZ u v q + α q * weakChartComplexField u v q) :
    ∃ S A : ℂ → ℂ, Continuous S ∧
      (∀ z, Complex.exp (-S z) * F (chartComplexIso.symm z) = 0 ↔ F (chartComplexIso.symm z) = 0) ∧
      HasWeakFDerivOn (volume : Measure ℂ) (chartComplexOpens Ω)
        (fun z => Complex.exp (-S z) * F (chartComplexIso.symm z))
        (fun z => wirtingerPartsCLM (A z) (μ (chartComplexIso.symm z) * A z)) := by
  obtain ⟨S, A, hS, hzero, hD, _⟩ :=
    exists_chartWeakBeltrami_gauge_with_memLp u v hF hFae hμ hα hΩr hk he
  exact ⟨S, A, hS, hzero, hD⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_chartWeakBeltrami_gauge

#print axioms PLaplaceGenus.exists_chartWeakBeltrami_gauge_with_memLp
