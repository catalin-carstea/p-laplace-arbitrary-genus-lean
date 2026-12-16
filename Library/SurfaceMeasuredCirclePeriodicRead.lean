import SurfaceMeasuredCircleGlobalCurrent

noncomputable section

open Filter Function Set MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace PLaplaceGenus

/-- Select a real lift of a physical point in one of its covered arcs.
The chosen local parameter lies on the same circle and differs by an
integer from the original parameter. -/
theorem exists_component_parameter_arc_of_literalCircle
    {κ S X : Type*}
    (e : κ → Circle → X) (he : ∀ i, Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (component : S → κ) (arc : S → Set ℝ) (window : S → Set X)
    (hArc : ∀ j, (fun t : ℝ => e (component j) (Circle.exp ((2 * Real.pi) * t))) '' arc j = window j)
    (hCover : (univ : Set X) ⊆ ⋃ j, window j) (i : κ) (t : ℝ) :
    ∃ (j : S) (t' : ℝ) (m : ℤ), t' ∈ arc j ∧ component j = i ∧
      t' = t + m ∧
      Circle.exp ((2 * Real.pi) * t') = Circle.exp ((2 * Real.pi) * t) ∧
      e (component j) (Circle.exp ((2 * Real.pi) * t')) = e i (Circle.exp ((2 * Real.pi) * t)) := by
  let x := e i (Circle.exp ((2 * Real.pi) * t))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hCover (mem_univ x))
  have hImg : x ∈ (fun t : ℝ => e (component j) (Circle.exp ((2 * Real.pi) * t))) '' arc j :=
    (hArc j).symm ▸ hj
  obtain ⟨t', ht', hPoint⟩ := hImg
  have hi : component j = i := by
    by_contra hne
    exact (disjoint_left.mp (hd hne)) ⟨_, hPoint⟩ (mem_range_self _)
  have hEq : Circle.exp ((2 * Real.pi) * t') = Circle.exp ((2 * Real.pi) * t) := by
    apply he i
    simpa only [hi, x] using hPoint
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hEq
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨j, t', m, ht', hi, mul_left_cancel₀ hπ ?_, hEq, hPoint⟩
  rw [hm]
  ring

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M ι κ S : Type*} [TopologicalSpace M] [T2Space M] [Fintype κ]
    [ChartedSpace H M] [IsManifold HS ∞ M]
    [MeasurableSpace (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "atlasFam" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) atlasFam hpTop

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 220000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the actual global weak current and the exact flat chart germ at
a parameter of the same component lying in a chosen face arc. The measure
density and current can also be read at the original parameter. -/
theorem exists_surfaceMeasuredCircle_periodicFaceRead
    (e : κ → Circle → Bd M) (he : ∀ i, Injective (e i))
    (heDis : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (density : κ → Circle → ℝ≥0) (hDensity : ∀ i z, 0 < density i z)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (u : V)
    (v : ι → ChartPlane → Covector) (J : Bd M → ℝ)
    (B : S → MeasuredCurrentRectangle hc ho hpTop g σ u (circleComponentMeasuredBoundary e density))
    (component : S → κ) (arc : S → Set ℝ) (speed : S → ℝ → ℝ)
    (hCover : (univ : Set (Bd M)) ⊆ ⋃ j, (B j).window)
    (hArc : ∀ j, IsOpen (arc j) ∧
      (fun t : ℝ => e (component j) (Circle.exp ((2 * Real.pi) * t))) '' arc j = (B j).window)
    (hSpeed : ∀ j t, t ∈ arc j → 0 < speed j t)
    (hRead : ∀ j t, t ∈ arc j →
      let x := e (component j) (Circle.exp ((2 * Real.pi) * t))
      let y := fun t' : ℝ => (chartProductCoordinates ((c (B j).chart).coordinates
        (e (component j) (Circle.exp ((2 * Real.pi) * t'))).val)).2
      x.val ∈ (c (B j).chart).innerSource ∧
      y t ∈ (c (B j).chart).innerBoundaryWindow ∧
      (c (B j).chart).coordinates x.val = surfaceBoundaryLine (y t) ∧
      HasDerivAt y (-speed j t) t ∧
      (B j).current x =
        -speed j t * (surfaceChartFluxVector p.toReal g σ (B j).chart (v (B j).chart) (0, y t)).1 /
          (density (component j) (Circle.exp ((2 * Real.pi) * t)) : ℝ))
    (hNormal : ∀ j t, t ∈ arc j →
      let x := e (component j) (Circle.exp ((2 * Real.pi) * t))
      let y := (chartProductCoordinates ((c (B j).chart).coordinates x.val)).2
      J x = -speed j t * (surfaceChartFluxVector p.toReal g σ (B j).chart (v (B j).chart) (0,y)).1 /
        (density (component j) (Circle.exp ((2 * Real.pi) * t)) : ℝ))
    (i : κ) (t : ℝ) :
    ∃ (j : S) (t' : ℝ) (m : ℤ), t' ∈ arc j ∧ component j = i ∧ t' = t + m ∧
      Circle.exp ((2 * Real.pi) * t') = Circle.exp ((2 * Real.pi) * t) ∧
      e i (Circle.exp ((2 * Real.pi) * t')) = e i (Circle.exp ((2 * Real.pi) * t)) ∧
      0 < speed j t' ∧ 0 < density i (Circle.exp ((2 * Real.pi) * t)) ∧
      let x := e i (Circle.exp ((2 * Real.pi) * t'))
      let y := fun w : ℝ =>
        (chartProductCoordinates ((c (B j).chart).coordinates (e i (Circle.exp ((2 * Real.pi) * w))).val)).2
      x.val ∈ (c (B j).chart).innerSource ∧ y t' ∈ (c (B j).chart).innerBoundaryWindow ∧
      (c (B j).chart).coordinates x.val = surfaceBoundaryLine (y t') ∧
      (∀ᶠ w in nhds t', (c (B j).chart).coordinates (e i (Circle.exp ((2 * Real.pi) * w))).val =
        surfaceBoundaryLine (y w)) ∧
      HasDerivAt y (-speed j t') t' ∧
      J (e i (Circle.exp ((2 * Real.pi) * t))) =
        -speed j t' * (surfaceChartFluxVector p.toReal g σ (B j).chart (v (B j).chart) (0, y t')).1 /
          (density i (Circle.exp ((2 * Real.pi) * t)) : ℝ) := by
  obtain ⟨j, t', m, ht', hj, hShift, hCircle, _⟩ :=
    exists_component_parameter_arc_of_literalCircle e he heDis component arc
      (fun j => (B j).window) (fun j => (hArc j).2) hCover i t
  refine ⟨j, t', m, ht', hj, hShift, hCircle, congrArg (e i) hCircle,
    hSpeed j t' ht', hDensity _ _, ?_⟩
  have hh := hRead j t' ht'
  dsimp only at hh
  rw [hj] at hh
  refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_, hh.2.2.2.1, ?_⟩
  · filter_upwards [(hArc j).1.mem_nhds ht'] with w hw
    have h := (hRead j w hw).2.2.1
    dsimp only at h
    rwa [hj] at h
  · have h := hNormal j t' ht'
    dsimp only at h
    rw [hj] at h
    calc
      _ = J (e i (Circle.exp ((2 * Real.pi) * t'))) := by rw [hCircle]
      _ = _ := by
        rw [h]
        congr 1
        rw [hCircle]

#print axioms exists_component_parameter_arc_of_literalCircle
#print axioms exists_surfaceMeasuredCircle_periodicFaceRead

end PLaplaceGenus
