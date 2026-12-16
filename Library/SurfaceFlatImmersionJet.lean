import SurfaceFlatImmersionVoltage
import SurfaceJetsFromSmooth

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti
open scoped Manifold ContDiff NNReal Topology

namespace PLaplaceGenus.DirichletHolder
open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [Fintype ι] in
/-- The affine voltage of a flat developing immersion gives an exact
noncritical reference point in the same Hölder jet space as the Dirichlet
residual. The reference jet itself is independent of the exponent. -/
theorem exists_surfaceAffineVoltage_flatJet
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {α : ℝ≥0} (hα : α ≤ 1)
    (F : M → ChartPlane) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ F)
    (G : Mat₂) (hG : G.PosDef) (b : Covector) (hb : b ≠ 0)
    (g : SurfaceMetricInCharts c)
    (hdet : ∀ i q, q ∈ (c i).domain →
      0 < (euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)).det)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P) :
    let ℓ (x : M) := innerSL ℝ (WithLp.toLp 2 b) (F x)
    ∃ z : SurfaceJets α c,
      (∀ i (x : (c i).coordinateClosure), surfaceJetChartValue c z i x = ℓ ((c i).coordinates.symm x)) ∧
      (∀ i (x : (c i).coordinateClosure),
          lengthSq (g.coeff i x) (surfaceJetCovector c z i x) = lengthSq G b ∧
          surfaceJetCovector c z i x ≠ 0) ∧
      ∀ p : ℝ, 1 < p → ∀ i x, x ∈ (c i).domain →
        normalizedChartResidual c g (weightedSurfaceChartFlux c p g (fun _ => 1)
          (surfaceJetCovector c z)) i x = 0 := by
  intro ℓ
  have hdata (p : ℝ) (hp : 1 < p) :=
    surfaceAffineVoltage_flatStrongData c hc hp F hF G hG b hb g hdet hg
  obtain ⟨hℓ, _, _, hlen⟩ := hdata 2 (by norm_num)
  let z : SurfaceJets α c := surfaceChartJetsOfSmooth c hc hα hℓ (fun _ => ∅) (by simp)
  have hv (i : ι) (x : (c i).coordinateClosure) :
      surfaceJetCovector c z i x = surfaceChartCovector ℓ (c i) x :=
    surfaceChartJetsOfSmooth_covector c hc hα hℓ (fun _ => ∅) (by simp) i x
  refine ⟨z, fun i x => ?_, fun i x => ?_, fun p hp i x hx => ?_⟩
  · unfold surfaceJetChartValue
    rw [domainRead_of_mem _ _ x.2]
    rfl
  · rw [hv i x]
    obtain ⟨heq, hpos⟩ := hlen i x x.2
    refine ⟨heq, ?_⟩
    intro hz
    change lengthSq (g.coeff i x) (surfaceChartCovector ℓ (c i) x) = lengthSq G b at heq
    rw [hz, lengthSq, Matrix.mulVec_zero, dotProduct_zero] at heq
    exact hpos.ne' heq.symm
  · have hloc :
        weightedSurfaceChartFlux c p g (fun _ => 1) (surfaceJetCovector c z) i =ᶠ[𝓝 x]
          weightedSurfaceChartFlux c p g (fun _ => 1) (fun j => surfaceChartCovector ℓ (c j)) i := by
      filter_upwards [(c i).domain.isOpen.eventually_mem hx] with q hq
      unfold weightedSurfaceChartFlux
      rw [hv i ⟨q, (c i).domain_subset_coordinateClosure (hc i) hq⟩]
    have hD (j : Fin 2) :
        fderiv ℝ (fun y => weightedSurfaceChartFlux c p g (fun _ => 1)
          (surfaceJetCovector c z) i y j) x =
        fderiv ℝ (fun y => weightedSurfaceChartFlux c p g (fun _ => 1)
          (fun k => surfaceChartCovector ℓ (c k)) i y j) x :=
      (hloc.fun_comp (fun q : ChartPlane => q j)).fderiv_eq
    have heq : coordinateDivergence (weightedSurfaceChartFlux c p g (fun _ => 1)
        (surfaceJetCovector c z) i) x =
      coordinateDivergence (weightedSurfaceChartFlux c p g (fun _ => 1)
        (fun k => surfaceChartCovector ℓ (c k)) i) x := by
      rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum]
      simp_rw [hD]
    unfold normalizedChartResidual
    rw [heq, (show coordinateDivergence (weightedSurfaceChartFlux c p g (fun _ => 1)
      (fun k => surfaceChartCovector ℓ (c k)) i) x = 0 from (hdata p hp).2.2.1 i x hx), zero_div]

#print axioms exists_surfaceAffineVoltage_flatJet

end PLaplaceGenus.DirichletHolder
