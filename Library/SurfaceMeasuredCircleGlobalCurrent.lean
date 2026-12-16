import SurfaceMeasuredCircleCover

noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Manifold ENNReal NNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Fintype κ] [Nonempty (Bd M)]
  [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Trace" => BoundaryTraceSpace (p := p) c hc
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop
local notation "Test" => C^∞⟮𝓡 1, Bd M; 𝓘(ℝ), ℝ⟯

set_option maxHeartbeats 6700000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Glue the physical face reads of the same weak solution and substitute
the exact circle parameters in the continuous global density. -/
theorem exists_surfaceMeasuredCurrent_on_circleArcs
    (e : κ → Circle → Bd M) (he : ∀ i, Continuous (e i))
    (heCover : ∀ x, ∃ i z, e i z = x)
    (density : κ → Circle → ℝ≥0) (hdensity : ∀ i, Continuous (density i))
    (hden : ∀ i z, 0 < density i z)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (Λ : Trace →L[ℝ] ℝ)
    (hΛ : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ z : V, Λ (T z) = (a).metricFluxIntegral part.metric part.weighted u.val z.val)
    (v : ι → ChartPlane → Covector)
    {S : Type*} [Fintype S]
    (B : S → MeasuredCurrentRectangle hc ho hpTop g σ u (circleComponentMeasuredBoundary e density))
    (hCover : (univ : Set (Bd M)) ⊆ ⋃ i, (B i).window)
    (component : S → κ) (arc : S → Set ℝ) (speed : S → ℝ → ℝ)
    (hArc : ∀ j, (fun t : ℝ => e (component j) (Circle.exp ((2 * Real.pi) * t))) '' (arc j) =
      (B j).window)
    (hRead : ∀ j t, t ∈ arc j →
      let x := e (component j) (Circle.exp ((2 * Real.pi) * t))
      let y := (chartProductCoordinates ((c (B j).chart).coordinates x.val)).2
      (B j).current x =
        -speed j t * (surfaceChartFluxVector p.toReal g σ (B j).chart (v (B j).chart) (0,y)).1 /
          (density (component j) (Circle.exp ((2 * Real.pi) * t)) : ℝ)) :
    ∃ (J : Bd M → ℝ) (L : Test →ₗ[ℝ] Trace),
      Continuous J ∧
      (∀ k : Test, Λ (L k) = ∫ x, k x * J x ∂circleComponentMeasuredBoundary e density) ∧
      (∀ j t, t ∈ arc j →
        let x := e (component j) (Circle.exp ((2 * Real.pi) * t))
        let y := (chartProductCoordinates ((c (B j).chart).coordinates x.val)).2
        J x =
          -speed j t * (surfaceChartFluxVector p.toReal g σ (B j).chart (v (B j).chart) (0,y)).1 /
            (density (component j) (Circle.exp ((2 * Real.pi) * t)) : ℝ)) ∧
      (∀ (k : Test) (f : M → ℝ) (z : V), Continuous f →
        (∀ x : Bd M, f x.val = k x) →
        (∀ i, (W1p.value (z.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
          f ∘ (c i).coordinates.symm) → L k = T z) := by
  let μ := circleComponentMeasuredBoundary e density
  let : IsFiniteMeasure μ := isFiniteMeasure_circleComponentMeasuredBoundary e density hdensity
  let : μ.IsOpenPosMeasure := isOpenPosMeasure_circleComponentMeasuredBoundary e he heCover density hdensity hden
  obtain ⟨L, J, hJ, hAgree, _, hPair, hTrace⟩ :=
    exists_surfaceMeasuredCurrent_of_rectangles hc ho hp hpTop g σ hσ hσ₀
      ρ hρ u Λ hΛ μ B hCover
  refine ⟨J, L, hJ, hPair, ?_, hTrace⟩
  intro j t ht
  dsimp only
  have hx : e (component j) (Circle.exp ((2 * Real.pi) * t)) ∈ (B j).window := by
    rw [← hArc j]
    exact ⟨t, ht, rfl⟩
  rw [hAgree j hx]
  exact hRead j t ht

#print axioms exists_surfaceMeasuredCurrent_on_circleArcs

end PLaplaceGenus
