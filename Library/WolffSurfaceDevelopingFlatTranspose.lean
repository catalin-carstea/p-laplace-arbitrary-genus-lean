import WolffSurfaceDevelopingAdaptedTranspose
import WolffUndoNormalizedTest

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix BigOperators

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

/-- Cartesian partial derivative along the fixed adapted coordinate axis. -/
def adaptedChartPartial (i : Fin 2) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (chartAxis i)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
  {O : Opens E} (hO : O ≤ c.domain) (hadapt : EqOn (κ ∘ c.coordinates.symm) id O)

include hκ hc hO hadapt in
/-- An adapted chart turns the dual-frame divergence into a Cartesian
partial derivative, including its sign. -/
theorem surfaceDevelopingChartDiv_eq_adaptedChartPartial
    (i : Fin 2) (f : E → ℝ) {x : E} (hx : x ∈ O) :
    surfaceDevelopingChartDiv κ c i f x = adaptedChartPartial i f x := by
  have hvec : (fun y => f y • surfaceDevelopingDualChartVector κ c i y) =ᶠ[𝓝 x]
      (fun y => f y • chartAxis i) := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    rw [surfaceDevelopingDualChartVector, surfaceDevelopingJacobian_eq_one_of_adapted κ hκ c hc hO hadapt hy,
      inv_one, one_mulVec]
    simp only [chartAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single]
  rw [surfaceDevelopingChartDiv, coordinateDivergence_eq_sum]
  have hderiv (j : Fin 2) :
      fderiv ℝ (fun y => (f y • surfaceDevelopingDualChartVector κ c i y) j) x =
        fderiv ℝ (fun y => (f y • chartAxis i) j) x :=
    (hvec.fun_comp (fun v : E => v j)).fderiv_eq
  have hread (j : Fin 2) : (fun y => (f y • chartAxis i) j) = if j = i then f else 0 := by
    funext y
    by_cases hj : j = i
    · subst j
      simp [PiLp.smul_apply, chartAxis, EuclideanSpace.basisFun_apply]
    · simp [PiLp.smul_apply, chartAxis, EuclideanSpace.basisFun_apply, hj]
  simp only [hderiv, hread, adaptedChartPartial]
  rw [Finset.sum_eq_single i]
  · simp [chartAxis]
  · intro j _ hj
    simp [hj]
  · simp

include hκ hc hO hadapt in
/-- The actual developing-frame formal transpose on an adapted chart is
the Cartesian second-order transpose of the chart coefficients. -/
theorem surfaceDevelopingChartTranspose_eq_flat
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (φ : E → ℝ) {x : E} (hx : x ∈ O) :
    surfaceDevelopingChartTranspose κ c a b d φ x =
      (∑ i, ∑ j, adaptedChartPartial j
        (adaptedChartPartial i (fun y => a i j (c.coordinates.symm y) * φ y)) x) -
      (∑ i, adaptedChartPartial i (fun y => b i (c.coordinates.symm y) * φ y) x) +
      d (c.coordinates.symm x) * φ x := by
  have hD := surfaceDevelopingChartDiv_eq_adaptedChartPartial κ hκ c hc hO hadapt
  have h₂ (i j : Fin 2) :
      surfaceDevelopingChartDiv κ c j
          (surfaceDevelopingChartDiv κ c i (fun y => a i j (c.coordinates.symm y) * φ y)) x =
      adaptedChartPartial j
        (adaptedChartPartial i (fun y => a i j (c.coordinates.symm y) * φ y)) x := by
    rw [hD j _ hx]
    have he : surfaceDevelopingChartDiv κ c i (fun y => a i j (c.coordinates.symm y) * φ y)
        =ᶠ[𝓝 x] adaptedChartPartial i (fun y => a i j (c.coordinates.symm y) * φ y) := by
      filter_upwards [O.isOpen.mem_nhds hx] with y hy
      exact hD i _ hy
    exact congrArg (fun L : E →L[ℝ] ℝ => L (chartAxis j)) he.fderiv_eq
  simp only [surfaceDevelopingChartTranspose, h₂, hD _ _ hx]

#print axioms surfaceDevelopingChartDiv_eq_adaptedChartPartial
#print axioms surfaceDevelopingChartTranspose_eq_flat
end PLaplaceGenus.Wolff
