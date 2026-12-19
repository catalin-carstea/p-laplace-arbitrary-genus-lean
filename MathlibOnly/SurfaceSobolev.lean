module

public import MathlibOnly.Noncritical
public import MathlibOnly.Sobolev

@[expose] public noncomputable section

open Set MeasureTheory TopologicalSpace Metric
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.MathlibOnly

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- The trimmed open domain on the surface. -/
def source (c : RelativelyCompactSurfaceChart M) : Set M :=
  c.chart.symm '' ((Subtype.val : EuclideanHalfSpace 2 → SurfacePlane) ⁻¹'
    ball c.center.val c.radius)

/-- The part of the model chart used for interior integration. -/
def domain (c : RelativelyCompactSurfaceChart M) : Opens SurfacePlane where
  carrier := ball c.center.val c.radius ∩ {x | 0 < x 0}
  is_open' := isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))

variable [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The common interior of two chart domains, read in the first chart's coordinates. -/
def interiorOverlap (c d : RelativelyCompactSurfaceChart M) : Set SurfacePlane :=
  c.chart.extend (𝓡∂ 2) '' ((c.source ∩ d.source) ∩ (𝓡∂ 2).interior M)

end RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A field of local value-gradient jets in the trimmed charts. -/
abbrev LocalJets (p : ℝ≥0∞) :=
  ∀ i, JetLp volume (c i).domain p

/-- Local Sobolev jets describe a single surface function if their scalar representatives agree
almost everywhere on overlaps. The weak derivatives already belong to the jets. -/
def CompatibleJets (J : LocalJets c p) : Prop :=
  (∀ i, IsSobolevJet (J i)) ∧
    ∀ i j, ∀ᵐ x ∂(volume : Measure SurfacePlane).restrict ((c i).interiorOverlap (c j)),
      jetValue (J i) x = jetValue (J j) (((c i).coordinateChange (c j)) x)

end PLaplaceGenus.MathlibOnly
