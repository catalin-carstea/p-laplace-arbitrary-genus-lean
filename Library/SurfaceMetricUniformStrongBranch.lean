import SurfaceMetricFixedTraceBranch
import SurfaceResidualGerm
import UniformParameterBranch

noncomputable section

set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "MetricParam" => surfaceMetricCoefficientSpace c α
local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c
local notation "Y" => SurfaceHolder c α

omit [T2Space M] [Fintype ι] [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡∂ 2) ∞ M] in
private theorem eq_surfaceMetric_of_coeff_eq {g r : SurfaceMetricInCharts c} (h : g.coeff = r.coeff) :
    g = r := by
  cases g
  cases r
  cases h
  rfl

/-- Strong fixed-trace data for a perturbed metric, with a uniform lower
bound for the squared differential length in the reference metric. -/
def SurfaceMetricStrongFixedTrace
    (r : SurfaceMetricInCharts c) (z₀ : J) (s : ℝ) (p : ℝ) (A : MetricParam) (z : J) : Prop :=
  (∀ i (x : (c i).coordinateClosure), (c i).coordinates.symm x ∉ (𝓡∂ 2).interior M →
    surfaceJetChartValue c z i x = surfaceJetChartValue c z₀ i x) ∧
  (∀ i (x : (c i).coordinateClosure),
    s / 4 < lengthSq (r.coeff i x) (surfaceJetCovector c z i x)) ∧
  ∃ g : SurfaceMetricInCharts c,
    (∀ i x, (g.coeff i x) = metricCoefficientAtL c α i x A.val) ∧
    Nonempty (SurfaceResidualCoefficients c α r g (fun _ => 1)) ∧
    (∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z i x ≠ 0) ∧
    ∀ i x, x ∈ (c i).domain →
      normalizedChartResidual c r
        (weightedSurfaceChartFlux c p g (fun _ => 1) (surfaceJetCovector c z)) i x = 0

include hc horient in
/-- A compact exponent set admits one perturbation radius and one
metric-only bound when the reference jet solves all nearby exponents
and the Dirichlet derivatives are surjective. -/
theorem exists_surfaceUniformMetricStrongFixedTrace_of_surjective
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (A₀ : MetricParam) (hA₀ : ∀ i (x : (c i).coordinateClosure),
      (metricCoefficientAtL c α i x A₀.val).PosDef)
    (z₀ : J) (s : ℝ) (hs : 0 < s)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (hlen : ∀ i (x : (c i).coordinateClosure),
      lengthSq ((surfaceMetricOfCoefficientJets c α A₀ hA₀).coeff i x)
        (surfaceJetCovector c z₀ i x) = s)
    (hZero : ∀ p : ℝ, 1 < p → ∀ i x, x ∈ (c i).domain →
      let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
      normalizedChartResidual c r
        (weightedSurfaceChartFlux c p r (fun _ => 1) (surfaceJetCovector c z₀)) i x = 0)
    {I : Set ℝ} (hI : IsCompact I) (hI₁ : I ⊆ Ioi 1)
    (hOnto : ∀ p ∈ I, ∃ L : D →L[ℝ] Y, Surjective L ∧
      ∀ w i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
        let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
        let v := surfaceDirichletJetsToSurfaceJets c w
        (L w).val i x = normalizedChartResidual c r
          (surfaceJetLinearizedChartFlux c hc horient (g := r) (σ := fun _ => 1) p z₀ v hnc) i x) :
    let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ p ∈ I, ∀ A ∈ ball A₀ ε,
      ∃ z : J, SurfaceMetricStrongFixedTrace c r z₀ s p A z ∧ ‖z - z₀‖ ≤ K * dist A A₀ := by
  intro r
  let Spec := SurfaceMetricStrongFixedTrace c r z₀ s
  refine exists_uniform_parameterBranch (X := ℝ) (P := MetricParam) (Z := J) hI A₀ z₀ Spec ?_
  intro p₀
  let y₀ : ℝ × MetricParam := ((p₀ : ℝ), A₀)
  have hp₀ : (1 : ℝ) < p₀ := hI₁ p₀.property
  obtain ⟨L, hSurj, hL⟩ := hOnto p₀ p₀.property
  obtain ⟨g, Q, S, C, m, hg, hC, hS₀, hS, hTrace, ⟨t, ht, hLip, hRef⟩, hNear⟩ :=
    exists_surfaceMetricFixedTraceBranch_with_comparison c hc horient hα hcover root hroot ρ hρ
      A₀ hA₀ hp₀ z₀ hnc L hSurj hL (hZero p₀ hp₀)
  have hg₀ : g A₀ = r := eq_surfaceMetric_of_coeff_eq c
    (funext fun i => funext fun x => hg.self_of_nhds i x)
  let Q₀ : SurfaceResidualCoefficients c α r r (fun _ => 1) :=
    cast (congrArg (fun g' => SurfaceResidualCoefficients c α r g' (fun _ => 1)) hg₀) (Q A₀)
  have hq : ∀ i x, s / 2 ≤ jetQ (Q₀.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀ x := by
    intro i x
    rw [surfaceJetQ_eq_lengthSq c hc Q₀ hα]
    exact (half_le_self hs.le).trans_eq (hlen i x).symm
  have hRefLength : ∀ᶠ z in 𝓝 z₀, ∀ i (x : (c i).coordinateClosure),
      s / 4 < lengthSq (r.coeff i x) (surfaceJetCovector c z i x) := by
    have ha := surfaceJet_positive_neighborhood c hc Q₀ hα z₀ (fun _ => s / 2)
      (fun _ => half_pos hs) hq
    filter_upwards [ha] with z hz i x
    have h := hz i x
    rw [surfaceJetQ_eq_lengthSq c hc Q₀ hα] at h
    rw [show s / 4 = s / 2 / 2 by ring]
    exact h
  have hS' : Tendsto S (𝓝 y₀) (𝓝 z₀) := hS₀ ▸ hS.continuousAt
  have hg' : ∀ᶠ y : ℝ × MetricParam in 𝓝 y₀, ∀ i x, (g y.2).coeff i x = metricCoefficientAtL c α i x y.2.val :=
    (continuous_snd.continuousAt (x := y₀)).eventually hg
  have hp' : ∀ᶠ y : ℝ × MetricParam in 𝓝 y₀, 1 < y.1 :=
    (continuous_fst.continuousAt (x := y₀)).eventually (Ioi_mem_nhds hp₀)
  have hAll : {y : ℝ × MetricParam | y ∈ t ∧ 1 < y.1 ∧ Spec y.1 y.2 (S y)} ∈ 𝓝 y₀ := by
    filter_upwards [ht, hp', hNear, hg', hS'.eventually hRefLength] with y hyt hyp hnear hgy hleny
    refine ⟨hyt, hyp, hTrace y, hleny, g y.2, hgy, ⟨Q y.2⟩, ?_, hnear.2.1⟩
    intro i x hz
    have h := (hnear.2.2 i x).1.trans (hnear.2.2 i x).2
    rw [hz, lengthSq, Matrix.mulVec_zero, dotProduct_zero] at h
    exact (lt_irrefl 0) h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨δ, C, hδ, hC, fun p hp A hA => ?_⟩
  have hpair : (p, A) ∈ ball y₀ δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp, hA⟩
  have hbase : (p, A₀) ∈ ball y₀ δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hp, by simpa only [y₀, dist_self] using hδ⟩
  have hSp : S (p, A₀) = z₀ := hRef p (hball hbase).1 (hZero p (hball hbase).2.1)
  have hnorm := hLip.dist_le_mul (p, A) (hball hpair).1 (p, A₀) (hball hbase).1
  rw [hSp, dist_eq_norm, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
    Real.coe_toNNReal _ hC] at hnorm
  exact ⟨S (p, A), (hball hpair).2.2, hnorm⟩

#print axioms exists_surfaceUniformMetricStrongFixedTrace_of_surjective

end PLaplaceGenus.DirichletHolder
