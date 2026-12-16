import WolffSurfaceDevelopingCompactTestLift

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The differential of the developing map is the identity in its own
coordinates, so its physical adapted-area density equals one there. -/
theorem surfaceDevelopingJacobian_eq_one_of_adapted
    [T2Space M] [IsManifold (𝓡∂ 2) ∞ M]
    (κ : M → ChartPlane) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ κ)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {O : Opens ChartPlane} (hO : O ≤ c.domain)
    (hadapt : EqOn (κ ∘ c.coordinates.symm) id O) {x : ChartPlane} (hx : x ∈ O) :
    surfaceDevelopingJacobian κ c x = 1 := by
  have he : κ ∘ c.coordinates.symm =ᶠ[𝓝 x] id := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    exact hadapt hy
  rw [surfaceDevelopingJacobian_eq_fderiv κ hκ c hc (hO hx), he.fderiv_eq, fderiv_id]
  exact LinearMap.toMatrix_id _

theorem surfaceDevelopingAreaDensity_eq_one_of_adapted
    [T2Space M] [IsManifold (𝓡∂ 2) ∞ M]
    (κ : M → ChartPlane) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ κ)
    (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {O : Opens ChartPlane} (hO : O ≤ c.domain)
    (hadapt : EqOn (κ ∘ c.coordinates.symm) id O) {x : ChartPlane} (hx : x ∈ O) :
    surfaceDevelopingAreaDensity κ c x = 1 := by
  simp [surfaceDevelopingAreaDensity, surfaceDevelopingJacobian_eq_one_of_adapted κ hκ c hc hO hadapt hx]

/-- The chart transpose depends only on the germ of its local test. -/
theorem surfaceDevelopingChartTranspose_congr_test
    (κ : M → ChartPlane) (c : RelativelyCompactSurfaceChart M)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    {η φ : ChartPlane → ℝ} {x : ChartPlane} (h : η =ᶠ[𝓝 x] φ) :
    surfaceDevelopingChartTranspose κ c a b d η x =
      surfaceDevelopingChartTranspose κ c a b d φ x := by
  have hMul (u : ChartPlane → ℝ) :
      (fun y => u y * η y) =ᶠ[𝓝 x] (fun y => u y * φ y) :=
    h.mono fun y hy => congrArg (u y * ·) hy
  have hDiv (u : ChartPlane → ℝ) (i : Fin 2) :
      surfaceDevelopingChartDiv κ c i (fun y => u y * η y) =ᶠ[𝓝 x]
        surfaceDevelopingChartDiv κ c i (fun y => u y * φ y) :=
    (hMul u).eventually_nhds.mono fun _ hy => surfaceDevelopingChartDiv_congr κ c hy
  have h₂ (i j : Fin 2) :
      surfaceDevelopingChartDiv κ c j
        (surfaceDevelopingChartDiv κ c i (fun y => a i j (c.coordinates.symm y) * η y)) x =
      surfaceDevelopingChartDiv κ c j
        (surfaceDevelopingChartDiv κ c i (fun y => a i j (c.coordinates.symm y) * φ y)) x :=
    surfaceDevelopingChartDiv_congr κ c (hDiv _ _)
  have h₁ (i : Fin 2) :
      surfaceDevelopingChartDiv κ c i (fun y => b i (c.coordinates.symm y) * η y) x =
      surfaceDevelopingChartDiv κ c i (fun y => b i (c.coordinates.symm y) * φ y) x :=
    surfaceDevelopingChartDiv_congr κ c (hMul _)
  simp only [surfaceDevelopingChartTranspose, h₂, h₁, h.eq_of_nhds]

#print axioms surfaceDevelopingJacobian_eq_one_of_adapted
#print axioms surfaceDevelopingAreaDensity_eq_one_of_adapted
#print axioms surfaceDevelopingChartTranspose_congr_test
end PLaplaceGenus.Wolff
