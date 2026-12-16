import SurfaceMetricJointResidual
import SurfaceCoefficientReferenceDensity
import SurfaceJointDerivative

noncomputable section

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 195000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "P" => surfaceMetricCoefficientSpace c α
local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c
local notation "Y" => SurfaceHolder c α
local notation "I" => surfaceDirichletJetsToSurfaceJets c

omit [T2Space M] [Fintype ι] [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡∂ 2) ∞ M] in
private theorem metric_eq_of_coeff_eq {g r : SurfaceMetricInCharts c} (h : g.coeff = r.coeff) :
    g = r := by
  cases g
  cases r
  cases h
  rfl

include hc horient in
/-- A noncritical background persists for simultaneous variations of the
exponent and the atlas metric jet when the homogeneous conductivity
Dirichlet operator is surjective. The resulting strong branch has the same
pointwise boundary values and is locally Lipschitz in the parameter norm. -/
theorem exists_surfaceMetricFixedTraceBranch_with_comparison
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (A₀ : P) (hA₀ : ∀ i (x : (c i).coordinateClosure),
      (metricCoefficientAtL c α i x A₀.val).PosDef)
    {p₀ : ℝ} (hp₀ : 1 < p₀) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D →L[ℝ] Y) (hSurj : Surjective L)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
      (L w).val i x = normalizedChartResidual c r
        (surfaceJetLinearizedChartFlux c hc horient (g := r) (σ := fun _ => 1) p₀ z₀ (I w) hnc) i x)
    (hZero : ∀ i x, x ∈ (c i).domain →
      let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
      normalizedChartResidual c r
        (weightedSurfaceChartFlux c p₀ r (fun _ => 1) (surfaceJetCovector c z₀)) i x = 0) :
    let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
    ∃ (g : P → SurfaceMetricInCharts c)
      (_Q : ∀ A, SurfaceResidualCoefficients c α r (g A) (fun _ => 1))
      (S : ℝ × P → J) (C : ℝ) (m : ι → ℝ),
      (∀ᶠ A in 𝓝 A₀, ∀ i x, (g A).coeff i x = metricCoefficientAtL c α i x A.val) ∧
      0 ≤ C ∧ S (p₀, A₀) = z₀ ∧ ContDiffAt ℝ ∞ S (p₀, A₀) ∧
      (∀ y i (x : (c i).coordinateClosure), (c i).coordinates.symm x ∉ (𝓡∂ 2).interior M →
        surfaceJetChartValue c (S y) i x = surfaceJetChartValue c z₀ i x) ∧
      (∃ t ∈ 𝓝 (p₀, A₀), LipschitzOnWith C.toNNReal S t ∧
        ∀ e : ℝ, (e, A₀) ∈ t →
          (∀ i x, x ∈ (c i).domain → normalizedChartResidual c r
            (weightedSurfaceChartFlux c e r (fun _ => 1) (surfaceJetCovector c z₀)) i x = 0) →
          S (e, A₀) = z₀) ∧
      ∀ᶠ y in 𝓝 (p₀, A₀), ‖S y - z₀‖ ≤ C * ‖y - (p₀, A₀)‖ ∧
        (∀ i x, x ∈ (c i).domain → normalizedChartResidual c r
          (weightedSurfaceChartFlux c y.1 (g y.2) (fun _ => 1) (surfaceJetCovector c (S y))) i x = 0) ∧
        ∀ i (x : (c i).coordinateClosure),
          0 < m i / 2 ∧ m i / 2 < lengthSq ((g y.2).coeff i x) (surfaceJetCovector c (S y) i x) := by
  intro r
  obtain ⟨V, hV⟩ := exists_surfaceCoefficientReferenceDensity c hc A₀ hA₀
  obtain ⟨g, Q, F, hg, hFa, hRead, m, hm, hPos⟩ :=
    exists_surfaceMetricJointResidual_analytic c hc horient hα hcover r V hV A₀ hA₀ hp₀ z₀ hnc
  have hg₀ : g A₀ = r :=
    metric_eq_of_coeff_eq c (funext fun i => funext fun x => hg.self_of_nhds i x)
  let Q₀ : SurfaceResidualCoefficients c α r r (fun _ => 1) := hg₀ ▸ Q A₀
  let Y₀ : ℝ × P := (p₀, A₀)
  let φ (v : D) := (Y₀, z₀ + I v)
  have hφa : AnalyticAt ℝ φ 0 :=
    analyticAt_const.prod (analyticAt_const.add ((surfaceDirichletJetsToSurfaceJets c).analyticAt _))
  have hφ : Tendsto φ (𝓝 0) (𝓝 (Y₀, z₀)) := by
    have ht := hφa.continuousAt
    change Tendsto φ (𝓝 0) (𝓝 (φ 0)) at ht
    simpa only [φ, map_zero, add_zero] using ht
  have hFiber := hφ.eventually hRead
  have hFiber' : ∀ᶠ v in 𝓝 (0 : D), ∀ i (x : (c i).coordinateClosure),
      (x : ChartPlane) ∈ (c i).domain →
      (F (Y₀, z₀ + I v)).val i x = normalizedChartResidual c r
        (weightedSurfaceChartFlux c p₀ r (fun _ => 1) (surfaceJetCovector c (z₀ + I v))) i x := by
    simpa only [φ, Y₀, hg₀] using hFiber
  have hD := surfaceJointDirichletDerivative_eq c hc horient Q₀ hα hcover hp₀ Y₀ z₀ hnc F hFa hFiber' L hL
  have hIso := surfaceDirichletLinearized_isInvertible_of_surjective
    c hc horient Q₀ continuous_const (fun _ => zero_lt_one) hcover root hroot ρ hρ hp₀ z₀ hnc L hSurj hL
  obtain ⟨S, C, hC, hS₀, hS, hTrace, ⟨t, ht, hLip, hUniq⟩, hNear⟩ :=
    exists_surfaceJetFixedTraceBranch_with_comparison c hc r (Prod.fst : ℝ × P → ℝ)
      (g ∘ Prod.snd) (fun _ _ => 1) Y₀ z₀ F hFa hRead m hm hPos
      (by simpa only [Function.comp_apply, Y₀, hg₀] using hZero) (hD.symm ▸ hIso)
  have hcst : Tendsto (fun y : ℝ × P => (y, z₀)) (𝓝 Y₀) (𝓝 (Y₀, z₀)) :=
    continuousAt_id.prodMk continuousAt_const
  have hRead₀ := hcst.eventually hRead
  let t' := t ∩ {y : ℝ × P | ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
    (F (y, z₀)).val i x = normalizedChartResidual c r
      (weightedSurfaceChartFlux c y.1 (g y.2) (fun _ => 1) (surfaceJetCovector c z₀)) i x}
  have ht' : t' ∈ 𝓝 Y₀ := inter_mem ht hRead₀
  refine ⟨g, Q, S, C, m, hg, hC, hS₀, hS, hTrace,
    ⟨t', ht', hLip.mono inter_subset_left, fun e he hzero => ?_⟩, hNear⟩
  apply hUniq (e, A₀) he.1
  apply surfaceHolder_eq_of_domain c hc
  intro i x hx
  have heq := he.2 i x hx
  change (F ((e, A₀), z₀)).val i x = normalizedChartResidual c r
    (weightedSurfaceChartFlux c e (g A₀) (fun _ => 1) (surfaceJetCovector c z₀)) i x at heq
  rw [hg₀, hzero i x hx] at heq
  exact heq

include hc horient in
/-- A noncritical background persists for simultaneous variations of the
exponent and the atlas metric jet when the homogeneous conductivity
Dirichlet operator is surjective. The resulting strong branch has the same
pointwise boundary values and is locally Lipschitz in the parameter norm. -/
theorem exists_surfaceMetricFixedTraceBranch_of_surjective
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (A₀ : P) (hA₀ : ∀ i (x : (c i).coordinateClosure),
      (metricCoefficientAtL c α i x A₀.val).PosDef)
    {p₀ : ℝ} (hp₀ : 1 < p₀) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D →L[ℝ] Y) (hSurj : Surjective L)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
      (L w).val i x = normalizedChartResidual c r
        (surfaceJetLinearizedChartFlux c hc horient (g := r) (σ := fun _ => 1) p₀ z₀ (I w) hnc) i x)
    (hZero : ∀ i x, x ∈ (c i).domain →
      let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
      normalizedChartResidual c r
        (weightedSurfaceChartFlux c p₀ r (fun _ => 1) (surfaceJetCovector c z₀)) i x = 0) :
    let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
    ∃ (g : P → SurfaceMetricInCharts c)
      (_Q : ∀ A, SurfaceResidualCoefficients c α r (g A) (fun _ => 1))
      (S : ℝ × P → J) (C : ℝ) (m : ι → ℝ),
      (∀ᶠ A in 𝓝 A₀, ∀ i x, (g A).coeff i x = metricCoefficientAtL c α i x A.val) ∧
      0 ≤ C ∧ S (p₀, A₀) = z₀ ∧ ContDiffAt ℝ ∞ S (p₀, A₀) ∧
      (∀ y i (x : (c i).coordinateClosure), (c i).coordinates.symm x ∉ (𝓡∂ 2).interior M →
        surfaceJetChartValue c (S y) i x = surfaceJetChartValue c z₀ i x) ∧
      ∀ᶠ y in 𝓝 (p₀, A₀), ‖S y - z₀‖ ≤ C * ‖y - (p₀, A₀)‖ ∧
        (∀ i x, x ∈ (c i).domain → normalizedChartResidual c r
          (weightedSurfaceChartFlux c y.1 (g y.2) (fun _ => 1) (surfaceJetCovector c (S y))) i x = 0) ∧
        ∀ i (x : (c i).coordinateClosure),
          0 < m i / 2 ∧ m i / 2 < lengthSq ((g y.2).coeff i x) (surfaceJetCovector c (S y) i x) := by
  intro r
  obtain ⟨g, Q, S, C, m, hg, hC, hS₀, hS, hTrace, _, hNear⟩ :=
    exists_surfaceMetricFixedTraceBranch_with_comparison
      c hc horient hα hcover root hroot ρ hρ A₀ hA₀ hp₀ z₀ hnc L hSurj hL hZero
  exact ⟨g, Q, S, C, m, hg, hC, hS₀, hS, hTrace, hNear⟩

#print axioms exists_surfaceMetricFixedTraceBranch_with_comparison
#print axioms exists_surfaceMetricFixedTraceBranch_of_surjective

end PLaplaceGenus.DirichletHolder
