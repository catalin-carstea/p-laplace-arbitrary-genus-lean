import SurfaceResidualJoint
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c
local notation "Y" => SurfaceHolder c α
local notation "S₀" => surfaceDirichletJetsToSurfaceJets c

omit [Fintype ι] in
include hc in
/-- The inner planar domains are dense in the closed cores, so their
scalar readings determine every element of the compatible Hölder range. -/
theorem surfaceHolder_eq_of_domain {a b : Y}
    (h : ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      a.val i x = b.val i x) : a = b := by
  apply Subtype.ext
  funext i
  ext x
  let s := (c i).coordinateClosure
  have hEq : EqOn (domainRead s (a.val i)) (domainRead s (b.val i)) (c i).domain := by
    intro q hq
    rw [domainRead_of_mem _ _ ((c i).domain_subset_coordinateClosure (hc i) hq),
      domainRead_of_mem _ _ ((c i).domain_subset_coordinateClosure (hc i) hq)]
    exact h i ⟨q, (c i).domain_subset_coordinateClosure (hc i) hq⟩ hq
  have he := hEq.of_subset_closure (continuousOn_domainRead s (a.val i).toBoundedContinuousFunction)
    (continuousOn_domainRead s (b.val i).toBoundedContinuousFunction)
    ((c i).domain_subset_coordinateClosure (hc i))
    ((c i).coordinateClosure_eq_closure_domain (hc i)).le x.2
  change domainRead s (a.val i) x = domainRead s (b.val i) x at he
  rw [domainRead_of_mem s (a.val i) (show (x : ChartPlane) ∈ s from x.2),
    domainRead_of_mem s (b.val i) (show (x : ChartPlane) ∈ s from x.2)] at he
  exact he

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

include hc in
/-- The analytic strong residual gives a smooth fixed-trace branch when
its homogeneous Dirichlet derivative is invertible. The branch retains the
noncritical estimate and has locally linear displacement in the parameters. -/
theorem exists_surfaceJetFixedTraceBranch_with_comparison
    (reference : SurfaceMetricInCharts c) (p : K → ℝ)
    (g : K → SurfaceMetricInCharts c) (σ : K → M → ℝ)
    (y₀ : K) (z₀ : J) (F : K × J → Y)
    (hFa : AnalyticAt ℝ F (y₀, z₀))
    (hRead : ∀ᶠ w in 𝓝 (y₀, z₀), ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      (F w).val i x = normalizedChartResidual c reference
        (weightedSurfaceChartFlux c (p w.1) (g w.1) (σ w.1) (surfaceJetCovector c w.2)) i x)
    (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (hPos : ∀ᶠ w in 𝓝 (y₀, z₀), ∀ i (x : (c i).coordinateClosure),
      m i / 2 < lengthSq ((g w.1).coeff i x) (surfaceJetCovector c w.2 i x))
    (hZero : ∀ i x, x ∈ (c i).domain → normalizedChartResidual c reference
      (weightedSurfaceChartFlux c (p y₀) (g y₀) (σ y₀) (surfaceJetCovector c z₀)) i x = 0)
    (hInv : (fderiv ℝ (fun w : K × D => F (w.1, z₀ + S₀ w.2)) (y₀, 0) ∘L
      ContinuousLinearMap.inr ℝ K D).IsInvertible) :
    ∃ (S : K → J) (C : ℝ), 0 ≤ C ∧ S y₀ = z₀ ∧ ContDiffAt ℝ ∞ S y₀ ∧
      (∀ y i (x : (c i).coordinateClosure), (c i).coordinates.symm x ∉ (𝓡∂ 2).interior M →
        surfaceJetChartValue c (S y) i x = surfaceJetChartValue c z₀ i x) ∧
      (∃ t ∈ 𝓝 y₀, LipschitzOnWith C.toNNReal S t ∧
        ∀ y ∈ t, F (y, z₀) = 0 → S y = z₀) ∧
      ∀ᶠ y in 𝓝 y₀, ‖S y - z₀‖ ≤ C * ‖y - y₀‖ ∧
        (∀ i x, x ∈ (c i).domain → normalizedChartResidual c reference
          (weightedSurfaceChartFlux c (p y) (g y) (σ y) (surfaceJetCovector c (S y))) i x = 0) ∧
        ∀ i (x : (c i).coordinateClosure),
          0 < m i / 2 ∧ m i / 2 < lengthSq ((g y).coeff i x) (surfaceJetCovector c (S y) i x) := by
  let I : D →L[ℝ] J := S₀
  let A (w : K × D) := (w.1, z₀ + I w.2)
  let G := F ∘ A
  have hA : AnalyticAt ℝ A (y₀, 0) :=
    analyticAt_fst.prod (analyticAt_const.add ((I.comp (ContinuousLinearMap.snd ℝ K D)).analyticAt _))
  have hA₀ : A (y₀, 0) = (y₀, z₀) := by simp [A]
  have hGa : AnalyticAt ℝ G (y₀, 0) := hFa.comp_of_eq hA hA₀
  have hG₀ : G (y₀, 0) = 0 := by
    change F (A (y₀, 0)) = 0
    rw [hA₀]
    apply surfaceHolder_eq_of_domain c hc
    intro i x hx
    simpa using (hRead.self_of_nhds i x hx).trans (hZero i x hx)
  have hG : ContDiffAt ℝ ∞ G (y₀, 0) := hGa.contDiffAt
  have hinv : (fderiv ℝ G (y₀, 0) ∘L ContinuousLinearMap.inr ℝ K D).IsInvertible := hInv
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let ψ := hG.implicitFunction hn hinv
  have hψ₀ : ψ y₀ = 0 := hG.implicitFunction_apply_self hn hinv
  have hψ : ContDiffAt ℝ ∞ ψ y₀ := hG.contDiffAt_implicitFunction hn hinv
  let S (y : K) := z₀ + I (ψ y)
  have hS₀ : S y₀ = z₀ := by simp [S, hψ₀]
  have hS : ContDiffAt ℝ ∞ S y₀ := contDiffAt_const.add (I.contDiff.contDiffAt.comp y₀ hψ)
  have hST : Tendsto (fun y => (y, S y)) (𝓝 y₀) (𝓝 (y₀, z₀)) := by
    have ht : ContinuousAt (fun y : K => (y, S y)) y₀ :=
      continuousAt_id.prodMk hS.continuousAt
    change Tendsto (fun y : K => (y, S y)) (𝓝 y₀) (𝓝 (y₀, S y₀)) at ht
    rwa [hS₀] at ht
  obtain ⟨C, t, ht, htLip⟩ := (hS.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  have ht' : ∀ᶠ y in 𝓝 y₀, y ∈ t := ht
  have hG' : ∀ᶠ y in 𝓝 y₀, G (y, ψ y) = 0 := by
    simpa only [hG₀] using hG.eventually_apply_implicitFunction hn hinv
  have hUnique : ∀ᶠ y in 𝓝 y₀, G (y, 0) = G (y₀, 0) ↔ ψ y = 0 := by
    have htend : Tendsto (fun y : K => (y, (0 : D))) (𝓝 y₀) (𝓝 (y₀, 0)) :=
      continuousAt_id.prodMk continuousAt_const
    exact htend.eventually (hG.eventually_apply_eq_iff_implicitFunction hn hinv)
  let t' := t ∩ {y | G (y, 0) = G (y₀, 0) ↔ ψ y = 0}
  have ht'nhds : t' ∈ 𝓝 y₀ := inter_mem ht hUnique
  have hLip' : LipschitzOnWith (C : ℝ).toNNReal S t' := by
    simpa only [Real.toNNReal_coe] using htLip.mono (s := t') inter_subset_left
  refine ⟨S, C, C.coe_nonneg, hS₀, hS, ?_, ⟨t', ht'nhds, hLip', ?_⟩, ?_⟩
  · intro y i x hx
    simp only [surfaceJetChartValue, domainRead_of_mem _ _ x.2]
    have hz : ((ψ y).val i).val.1 x = 0 := ((ψ y).val i).property.2.2 x hx
    change ((z₀.val i).val.1 + ((I (ψ y)).val i).val.1) x = (z₀.val i).val.1 x
    change (z₀.val i).val.1 x + ((I (ψ y)).val i).val.1 x = (z₀.val i).val.1 x
    rw [show ((I (ψ y)).val i).val.1 x = 0 from hz, add_zero]
  · intro y hy hf
    have he : G (y, 0) = G (y₀, 0) := by
      rw [hG₀]
      simpa only [G, Function.comp_apply, A, map_zero, add_zero] using hf
    have hyu : G (y, 0) = G (y₀, 0) ↔ ψ y = 0 := hy.2
    simp only [S, hyu.mp he, map_zero, add_zero]
  · filter_upwards [hG', hST.eventually hRead, hST.eventually hPos, ht'] with y hy hread hpos hyt
    refine ⟨?_, ?_, fun i x => ⟨half_pos (hm i), hpos i x⟩⟩
    · simpa only [dist_eq_norm, hS₀] using htLip.dist_le_mul y hyt y₀ (mem_of_mem_nhds ht)
    · intro i x hx
      let q : (c i).coordinateClosure := ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩
      have heq : F (y, S y) = 0 := hy
      have h := (hread i q hx).symm
      rw [heq, show ((0 : Y).val i) q = 0 from rfl] at h
      exact h

include hc in
/-- The analytic strong residual gives a smooth fixed-trace branch when
its homogeneous Dirichlet derivative is invertible. The branch retains the
noncritical estimate and has locally linear displacement in the parameters. -/
theorem exists_surfaceJetFixedTraceBranch_of_invertible
    (reference : SurfaceMetricInCharts c) (p : K → ℝ)
    (g : K → SurfaceMetricInCharts c) (σ : K → M → ℝ)
    (y₀ : K) (z₀ : J) (F : K × J → Y)
    (hFa : AnalyticAt ℝ F (y₀, z₀))
    (hRead : ∀ᶠ w in 𝓝 (y₀, z₀), ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      (F w).val i x = normalizedChartResidual c reference
        (weightedSurfaceChartFlux c (p w.1) (g w.1) (σ w.1) (surfaceJetCovector c w.2)) i x)
    (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (hPos : ∀ᶠ w in 𝓝 (y₀, z₀), ∀ i (x : (c i).coordinateClosure),
      m i / 2 < lengthSq ((g w.1).coeff i x) (surfaceJetCovector c w.2 i x))
    (hZero : ∀ i x, x ∈ (c i).domain → normalizedChartResidual c reference
      (weightedSurfaceChartFlux c (p y₀) (g y₀) (σ y₀) (surfaceJetCovector c z₀)) i x = 0)
    (hInv : (fderiv ℝ (fun w : K × D => F (w.1, z₀ + S₀ w.2)) (y₀, 0) ∘L
      ContinuousLinearMap.inr ℝ K D).IsInvertible) :
    ∃ (S : K → J) (C : ℝ), 0 ≤ C ∧ S y₀ = z₀ ∧ ContDiffAt ℝ ∞ S y₀ ∧
      (∀ y i (x : (c i).coordinateClosure), (c i).coordinates.symm x ∉ (𝓡∂ 2).interior M →
        surfaceJetChartValue c (S y) i x = surfaceJetChartValue c z₀ i x) ∧
      ∀ᶠ y in 𝓝 y₀, ‖S y - z₀‖ ≤ C * ‖y - y₀‖ ∧
        (∀ i x, x ∈ (c i).domain → normalizedChartResidual c reference
          (weightedSurfaceChartFlux c (p y) (g y) (σ y) (surfaceJetCovector c (S y))) i x = 0) ∧
        ∀ i (x : (c i).coordinateClosure),
          0 < m i / 2 ∧ m i / 2 < lengthSq ((g y).coeff i x) (surfaceJetCovector c (S y) i x) := by
  obtain ⟨S, C, hC, hS₀, hS, hTrace, _, hNear⟩ :=
    exists_surfaceJetFixedTraceBranch_with_comparison c hc reference p g σ y₀ z₀ F
      hFa hRead m hm hPos hZero hInv
  exact ⟨S, C, hC, hS₀, hS, hTrace, hNear⟩

#print axioms surfaceHolder_eq_of_domain
#print axioms exists_surfaceJetFixedTraceBranch_with_comparison
#print axioms exists_surfaceJetFixedTraceBranch_of_invertible

end PLaplaceGenus.DirichletHolder
