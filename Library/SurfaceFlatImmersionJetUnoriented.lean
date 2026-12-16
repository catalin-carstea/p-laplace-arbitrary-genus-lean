import SurfaceFlatImmersionJet
import SurfaceFlatMetricCoefficient
import FlatImmersionAffineUnoriented

noncomputable section

set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti
open scoped Manifold ContDiff NNReal Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

local notation "E" => ChartPlane

/-- The affine immersion jet solves the strong flat equation on every
sheet, regardless of the orientation of the developing immersion. -/
theorem exists_surfaceAffineVoltage_flatJet_unoriented
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {α : ℝ≥0} (hα : α ≤ 1)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (G : Mat₂) (hG : G.PosDef) (b : Covector) (hb : b ≠ 0)
    (g : SurfaceMetricInCharts c)
    (hdet : ∀ i q, q ∈ (c i).domain →
      (euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)).det ≠ 0)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P) :
    let ℓ (x : M) := innerSL ℝ (WithLp.toLp 2 b) (κ x)
    ∃ z : SurfaceJets α c,
      (∀ i (x : (c i).coordinateClosure), surfaceJetChartValue c z i x = ℓ ((c i).coordinates.symm x)) ∧
      (∀ i (x : (c i).coordinateClosure),
          lengthSq (g.coeff i x) (surfaceJetCovector c z i x) = lengthSq G b ∧
          surfaceJetCovector c z i x ≠ 0) ∧
      ∀ p : ℝ, 1 < p → ∀ i x, x ∈ (c i).domain →
        normalizedChartResidual c g (weightedSurfaceChartFlux c p g (fun _ => 1)
          (surfaceJetCovector c z)) i x = 0 := by
  intro ℓ
  have hℓ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ℓ :=
    (innerSL ℝ (WithLp.toLp 2 b)).contDiff.contMDiff.comp hκ
  let z : SurfaceJets α c := surfaceChartJetsOfSmooth c hc hα hℓ (fun _ => ∅) (by simp)
  let φ (i : ι) := κ ∘ (c i).coordinates.symm
  have hφ (i : ι) : ContDiffOn ℝ 2 (φ i) (c i).domain :=
    ((contDiffOn_coordinateClosure_infty_of_contMDiff c hc hκ i).of_le (by simp)).mono
      ((c i).domain_subset_coordinateClosure (hc i))
  have hZ (i : ι) (x : (c i).coordinateClosure) :
      surfaceJetCovector c z i x = surfaceChartCovector ℓ (c i) x :=
    surfaceChartJetsOfSmooth_covector c hc hα hℓ (fun _ => ∅) (by simp) i x
  have hv (i : ι) (q : E) (hq : q ∈ (c i).domain) :
      surfaceChartCovector ℓ (c i) q = (euclideanJacobian (fderiv ℝ (φ i) q))ᵀ *ᵥ b := by
    have h := immersionAffineVoltage_covector
      (((hφ i q hq).contDiffAt ((c i).domain.isOpen.mem_nhds hq)).differentiableAt (by norm_num)) b
    change (fun j => fderiv ℝ (ℓ ∘ (c i).coordinates.symm) q (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _ at h
    rw [(c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hℓ hq] at h
    exact h
  refine ⟨z, fun i x => ?_, fun i x => ?_, fun p _ i x hx => ?_⟩
  · unfold surfaceJetChartValue
    rw [domainRead_of_mem _ _ x.2]
    rfl
  · have hlen : EqOn (fun q => lengthSq (g.coeff i q) (surfaceChartCovector ℓ (c i) q))
        (fun _ => lengthSq G b) (c i).domain := by
      intro q hq
      change lengthSq (g.coeff i q) (surfaceChartCovector ℓ (c i) q) = lengthSq G b
      rw [hg i q hq, hv i q hq]
      exact lengthSq_affine_pullback (isUnit_iff_ne_zero.mpr (hdet i q hq)) b
    have hcv := surfaceChartCovector_continuousOn ℓ hℓ (c i) (hc i)
    have hcont : ContinuousOn (fun q => lengthSq (g.coeff i q) (surfaceChartCovector ℓ (c i) q))
        (c i).coordinateClosure := by
      intro q hq
      exact (continuousAt_lengthSq (g.coeff i q) (g.posDef i q hq) (surfaceChartCovector ℓ (c i) q))
        |>.comp_continuousWithinAt (f := fun y => (g.coeff i y, surfaceChartCovector ℓ (c i) y))
          ((g.continuousOn i q hq).prodMk (hcv q hq))
    have heq := hlen.of_subset_closure hcont continuousOn_const
      ((c i).domain_subset_coordinateClosure (hc i))
      ((c i).coordinateClosure_eq_closure_domain (hc i)).le x.property
    rw [hZ i x]
    refine ⟨heq, fun hz => ?_⟩
    change lengthSq (g.coeff i x) (surfaceChartCovector ℓ (c i) x) = lengthSq G b at heq
    rw [hz, lengthSq, Matrix.mulVec_zero, dotProduct_zero] at heq
    exact (hG.inv.dotProduct_mulVec_pos hb).ne' heq.symm
  · have hloc : weightedSurfaceChartFlux c p g (fun _ => 1) (surfaceJetCovector c z) i
        =ᶠ[𝓝 x] immersionAffineFlux p G b (φ i) := by
      filter_upwards [(c i).domain.isOpen.eventually_mem hx] with q hq
      unfold weightedSurfaceChartFlux immersionAffineFlux
      rw [hZ i ⟨q, (c i).domain_subset_coordinateClosure (hc i) hq⟩,
        hv i q hq, hg i q hq, one_smul]
    have hD (j : Fin 2) : fderiv ℝ (fun q =>
        weightedSurfaceChartFlux c p g (fun _ => 1) (surfaceJetCovector c z) i q j) x =
        fderiv ℝ (fun q => immersionAffineFlux p G b (φ i) q j) x :=
      (hloc.fun_comp (fun q : E => q j)).fderiv_eq
    have hdiv : coordinateDivergence (weightedSurfaceChartFlux c p g (fun _ => 1)
        (surfaceJetCovector c z) i) x = coordinateDivergence (immersionAffineFlux p G b (φ i)) x := by
      simp only [coordinateDivergence_eq_sum, hD]
    unfold normalizedChartResidual
    rw [hdiv, coordinateDivergence_immersionAffineFlux_zero_of_det_ne_zero p G b
      (c i).domain.isOpen (hφ i) (hdet i) hx]
    exact zero_div _

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceAffineVoltage_flatJet_unoriented
