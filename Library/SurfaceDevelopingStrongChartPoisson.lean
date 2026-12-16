import ChartPoissonStrongReadout
import SurfaceDevelopingFlatFlux

noncomputable section

open Function Set Matrix MeasureTheory
open scoped ContDiff Manifold Matrix Gradient BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "SB" => (𝓡∂ 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SB ∞ M]

/-- The weak equation for the pullback Euclidean conductivity gives the
exact classical coframe Laplacian on the chart of a smooth representative. -/
theorem surfaceDeveloping_chartPoisson_laplacian_of_weak_tests
    (κ : M → E) (hκ : ContMDiff SB 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv SB 𝓘(ℝ, E) κ x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hdet : ∀ q ∈ c.domain, 0 < (euclideanJacobian (fderiv ℝ (κ ∘ c.coordinates.symm) q)).det)
    {u g : E → ℝ} (hu : ContDiffOn ℝ ∞ u c.domain) (hg : ContinuousOn g c.domain)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ c.domain →
      let P (q : E) := surfaceDevelopingJacobian κ c q
      (∫ q in c.domain, fderiv ℝ φ q
        (WithLp.toLp 2 (conductivity 2 ((P q)ᵀ * 1 * P q) 0 *ᵥ WithLp.ofLp (∇ u q)))) =
      -(∫ q in c.domain, (surfaceDevelopingAreaDensity κ c q * g q) * φ q)) :
    EqOn (fun q => ∑ i : Fin 2, fderiv ℝ
      (fun y => fderiv ℝ u y (surfaceDevelopingDualChartVector κ c i y)) q
      (surfaceDevelopingDualChartVector κ c i q)) g c.domain := by
  let J := surfaceDevelopingAreaDensity κ c
  let B := surfaceDevelopingDualChartVector κ c
  let D (i : Fin 2) (y : E) := fderiv ℝ u y (B i y)
  let L (q : E) := ∑ i : Fin 2, fderiv ℝ (D i) q (B i q)
  let V := surfaceDevelopingChartFlux κ c u
  have hJ := contDiffOn_surfaceDevelopingAreaDensity κ hκ c hc hdet
  have hB := contDiffOn_surfaceDevelopingDualChartVector κ hκ hImm c hc
  have hD (i : Fin 2) : ContDiffOn ℝ ∞ (D i) c.domain :=
    (hu.fderiv_of_isOpen c.domain.isOpen (by simp)).clm_apply (hB i)
  have hL : ContDiffOn ℝ ∞ L c.domain := ContDiffOn.sum fun i _ =>
    ((hD i).fderiv_of_isOpen c.domain.isOpen (by simp)).clm_apply (hB i)
  have hV : ContDiffOn ℝ ∞ V c.domain := ContDiffOn.sum fun i _ =>
    (hJ.mul (hD i)).smul (hB i)
  have hdiv (q : E) (hq : q ∈ c.domain) : coordinateDivergence V q = J q * L q :=
    coordinateDivergence_surfaceDevelopingChartFlux κ hκ hImm c hc hdet hu hq
  have hstrong := eqOn_of_chartPoisson_weak_tests c.domain.isOpen
    (hV.differentiableOn (by simp)) (hJ.continuousOn.mul hL.continuousOn)
    (hJ.continuousOn.mul hg) hdiv (fun φ hφ hφs => by
      simpa only [V, surfaceDevelopingChartFlux_eq_flatConductivity, Pi.mul_apply] using hweak φ hφ hφs)
  intro q hq
  have hJpos : 0 < J q := by
    dsimp [J, surfaceDevelopingAreaDensity]
    rw [surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hq]
    exact abs_pos.mpr (hdet q hq).ne'
  exact mul_left_cancel₀ hJpos.ne' (hstrong hq)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_chartPoisson_laplacian_of_weak_tests
