import SurfaceMetricCoefficientSpace
import SurfaceResidualJoint

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "P" => surfaceMetricCoefficientSpace c α
local notation "J" => SurfaceJets α c

include hc horient in
/-- For a fixed unit weight, the actual exponent and metric coefficient
Banach spaces parameterize an analytic strong residual near a noncritical
jet. On the positive neighborhood the metric has exactly the requested
coefficient jets. -/
theorem exists_surfaceMetricJointResidual_analytic
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (reference : SurfaceMetricInCharts c)
    (V : ∀ i, HolderSpace α (c i).coordinateClosure ℝ)
    (hV : ∀ i (x : (c i).coordinateClosure),
      V i x = (Real.sqrt (reference.coeff i x).det)⁻¹)
    (A₀ : P) (hA₀ : ∀ i (x : (c i).coordinateClosure),
      (metricCoefficientAtL c α i x A₀.val).PosDef)
    {p₀ : ℝ} (hp₀ : 1 < p₀) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ (g : P → SurfaceMetricInCharts c)
      (_Q : ∀ A, SurfaceResidualCoefficients c α reference (g A) (fun _ => 1))
      (F : (ℝ × P) × J → SurfaceHolder c α),
      (∀ᶠ A in 𝓝 A₀, ∀ i x, (g A).coeff i x = metricCoefficientAtL c α i x A.val) ∧
      AnalyticAt ℝ F ((p₀, A₀), z₀) ∧
      (∀ᶠ w in 𝓝 ((p₀, A₀), z₀), ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
        (F w).val i x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c w.1.1 (g w.1.2) (fun _ => 1) (surfaceJetCovector c w.2)) i x) ∧
      ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
        ∀ᶠ w in 𝓝 ((p₀, A₀), z₀), ∀ i (x : (c i).coordinateClosure),
          m i / 2 < lengthSq ((g w.1.2).coeff i x) (surfaceJetCovector c w.2 i x) := by
  classical
  let Positive (A : P) : Prop := ∀ i (x : (c i).coordinateClosure),
    (metricCoefficientAtL c α i x A.val).PosDef
  let metric (A : P) : SurfaceMetricInCharts c :=
    if h : Positive A then surfaceMetricOfCoefficientJets c α A h
    else surfaceMetricOfCoefficientJets c α A₀ hA₀
  have hpos : ∀ᶠ A in 𝓝 A₀, Positive A :=
    eventually_surfaceMetricCoefficient_positive c α A₀ hA₀
  have hmet : ∀ᶠ A in 𝓝 A₀, ∀ i x, (metric A).coeff i x = metricCoefficientAtL c α i x A.val := by
    filter_upwards [hpos] with A hA i x
    simp only [metric, dite_eq_left hA, surfaceMetricOfCoefficientJets]
  let entries (A : P) (i : ι) := Matrix.of (A.val i)
  let b (A : P) (i : ι) : chartCoefficientJets α (c i).coordinateClosure := chartCoefficientConst 1
  have ha (i : ι) (j k : Fin 2) : AnalyticAt ℝ (fun A => entries A i j k) A₀ :=
    ((metricCoefficientEntryL c α i j k).comp (P).subtypeL).analyticAt A₀
  have hb (i : ι) : AnalyticAt ℝ (fun A => b A i) A₀ := analyticAt_const
  obtain ⟨t, ht, Q, hC, hB, hdC, hdB, hN⟩ :=
    exists_surfaceResidualCoefficients_analytic_of_chartJets c hc reference metric
      (fun _ _ => 1) A₀ entries b ha hb (by
        filter_upwards [hmet] with A hA i x
        refine ⟨?_, ?_⟩
        · rw [hA i x, metricCoefficientAtL_apply]
        · simp [b, chartCoefficientRead_of_mem, x.2]) V hV
  let g := metric ∘ t
  have hfst : AnalyticAt ℝ (Prod.fst : ℝ × P → ℝ) (p₀, A₀) := analyticAt_fst
  have hsnd : AnalyticAt ℝ (Prod.snd : ℝ × P → P) (p₀, A₀) := analyticAt_snd
  obtain ⟨F, hFa, hF, m, hm, hmF⟩ :=
    exists_surfaceJets_jointResidual_analytic c hc horient hα hcover reference Prod.fst
      (g ∘ Prod.snd) (fun _ _ => 1) (fun y => Q y.2) (p₀, A₀) z₀ hp₀ hfst
      (fun i j k => by simpa only [Function.comp_def] using (hC i j k).comp hsnd)
      (fun i j k => by simpa only [Function.comp_def] using (hB i j k).comp hsnd)
      (fun i j k => by simpa only [Function.comp_def] using (hdB i j k).comp hsnd)
      (fun i l j k => by simpa only [Function.comp_def] using (hdC i l j k).comp hsnd)
      (fun i => by simpa only [Function.comp_def] using (hN i).comp hsnd) hnc
  refine ⟨g, Q, F, ?_, hFa, hF, m, hm, hmF⟩
  filter_upwards [hmet, ht] with A hA h i x
  simpa only [g, Function.comp_apply, h, id_eq] using hA i x

#print axioms exists_surfaceMetricJointResidual_analytic

end PLaplaceGenus.DirichletHolder
