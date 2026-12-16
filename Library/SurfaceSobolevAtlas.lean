import SurfaceCharts
import SobolevChartFamily

open Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The overlap of two trimmed surface charts with its Euclidean topology. -/
noncomputable def overlapOpen (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) : Opens ChartPlane :=
  ⟨c.overlapInterior d, c.isOpen_overlapInterior d hc⟩

/-- A transition in an oriented smooth surface atlas satisfies the
quantitative hypotheses for the Sobolev pullback on trimmed overlaps. -/
noncomputable def orientedOverlap (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ x ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source x).det) :
    OrientedChartOverlap (c.overlapOpen d hc) (d.overlapOpen c hd) := by
  let h := c.coordinateChange_bounds d hc hd horient
  let B := h.2.choose
  let δ := h.2.choose_spec.choose
  have hbounds := h.2.choose_spec.choose_spec
  exact {
    toFun := c.coordinateChange d
    image_eq := c.coordinateChange_image_overlapInterior d
    differentiableOn := h.1
    injectiveOn := (c.coordinateChange d).injOn.mono (c.overlapInterior_subset_changeSource d)
    derivativeBound := B
    jacobianLower := δ
    derivative_bound := fun x hx => (hbounds.2 x hx).1
    jacobianLower_pos := hbounds.1
    jacobian_bound := fun x hx => (hbounds.2 x hx).2 }

/-- The planar Sobolev chart family obtained by restricting a smooth
surface atlas to the interiors of its trimmed charts. -/
noncomputable def toSobolevChartFamily {ι : Type*} (c : ι → RelativelyCompactSurfaceChart M)
    (hcharts : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det) : SobolevChartFamily ι where
  domain i := (c i).domain
  overlapSource i j := (c i).overlapOpen (c j) (hcharts i)
  overlapTarget i j := (c j).overlapOpen (c i) (hcharts j)
  source_le i j := (c i).overlapInterior_subset_domain (c j) (hcharts i)
  target_le i j := (c j).overlapInterior_subset_domain (c i) (hcharts j)
  transition i j := (c i).orientedOverlap (c j) (hcharts i) (hcharts j) (horient i j)

/-- The geometric Poincaré hypotheses for the chart family obtained
from a connected surface cover. -/
theorem toSobolevChartFamily_poincareGeometry {ι : Type*} [PreconnectedSpace M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hcharts : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    (hcover : (⋃ i, (c i).source) = univ) (root : ι) :
    let a := toSobolevChartFamily c hcharts horient
    (∀ i, Convex ℝ (a.domain i : Set ChartPlane) ∧
      Bornology.IsBounded (a.domain i : Set ChartPlane) ∧ volume (a.domain i : Set ChartPlane) ≠ 0) ∧
    ∀ i, Relation.ReflTransGen (fun j k => volume (a.overlapSource j k : Set ChartPlane) ≠ 0)
      root i := by
  intro a
  refine ⟨fun i => ⟨(c i).convex_domain, (c i).bounded_domain,
    (c i).domain.isOpen.measure_ne_zero _ (c i).domain_nonempty⟩, ?_⟩
  exact surfaceCharts_overlap_paths c hcover hcharts root

/-- A compact connected smooth surface with a selected oriented atlas
has a finite Sobolev chart cover with the overlap paths required by
Poincaré. The prescribed anchor remains in the cover. -/
theorem exists_finite_surfaceSobolevAtlas [CompactSpace M] [PreconnectedSpace M]
    (e : M → OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (hsource : ∀ x, x ∈ (e x).source) (hatlas : ∀ x, e x ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ x y, ∀ q ∈ ((𝓡∂ 2).extendCoordChange (e x) (e y)).source,
      0 < (fderivWithin ℝ ((𝓡∂ 2).extendCoordChange (e x) (e y))
        ((𝓡∂ 2).extendCoordChange (e x) (e y)).source q).det)
    (anchor : M) :
    ∃ (s : Finset M) (ha : anchor ∈ s) (c : (i : s) → RelativelyCompactSurfaceChart M)
      (a : SobolevChartFamily (↥s)),
      ((⋃ i, (c i).source) = univ) ∧
      (∀ i, (c i).chart = e i.val ∧ (c i).center = e i.val i.val) ∧
      (∀ i, a.domain i = (c i).domain) ∧
      (∀ i j, (a.overlapSource i j : Set ChartPlane) = (c i).overlapInterior (c j)) ∧
      (∀ i, Convex ℝ (a.domain i : Set ChartPlane) ∧
        Bornology.IsBounded (a.domain i : Set ChartPlane) ∧ volume (a.domain i : Set ChartPlane) ≠ 0) ∧
      ∀ i, Relation.ReflTransGen (fun j k => volume (a.overlapSource j k : Set ChartPlane) ≠ 0)
        ⟨anchor, ha⟩ i := by
  obtain ⟨s, ha, c, he, hcenter, hcover⟩ := exists_finite_surfaceCharts e hsource anchor
  have hcharts (i : s) : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M := he i ▸ hatlas i.val
  have hsign (i j : s) : ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det := by
    simpa only [coordinateChange, he i, he j] using horient i.val j.val
  refine ⟨s, ha, c, toSobolevChartFamily c hcharts hsign, hcover,
    fun i => ⟨he i, by rw [hcenter i, he i]⟩,
    fun _ => rfl, fun _ _ => rfl, ?_⟩
  exact toSobolevChartFamily_poincareGeometry c hcharts hsign hcover ⟨anchor, ha⟩

end RelativelyCompactSurfaceChart

end PLaplaceGenus

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.toSobolevChartFamily

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.toSobolevChartFamily_poincareGeometry

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_finite_surfaceSobolevAtlas
