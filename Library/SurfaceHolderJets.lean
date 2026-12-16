import CompatibleHolderJets
import SurfaceCoordinateClosure

open Set
open scoped ContDiff Manifold NNReal BoundedContinuousFunction

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Surface jets with no boundary condition. -/
noncomputable abbrev SurfaceJets (α : ℝ≥0) (c : ι → RelativelyCompactSurfaceChart M) :=
  compatibleChartJets (F := ℝ) α (fun i => (c i).coordinateClosure) (fun _ => ∅)
    (fun i q => (c i).coordinates.symm q)

/-- Surface jets with homogeneous Dirichlet data. -/
noncomputable abbrev SurfaceDirichletJets (α : ℝ≥0) (c : ι → RelativelyCompactSurfaceChart M) :=
  compatibleChartJets (F := ℝ) α (fun i => (c i).coordinateClosure)
    (fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
    (fun i q => (c i).coordinates.symm q)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem mapsTo_coordinateClosure_source (c : RelativelyCompactSurfaceChart M) :
    MapsTo c.coordinates c.source c.coordinateClosure :=
  fun x hx => ⟨x, subset_closure hx, rfl⟩

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem coordinates_inverse_mem_source (c : RelativelyCompactSurfaceChart M)
    {x : M} (hx : x ∈ c.source) : c.coordinates.symm (c.coordinates x) = x :=
  c.coordinates.left_inv (by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.source_subset hx)

omit [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
set_option maxHeartbeats 1500000 in
/-- The chart jets of a covering atlas determine one continuous function, also
when pointwise boundary conditions are imposed on the jets. -/
theorem existsUnique_continuous_surfaceJetValue
    (c : ι → RelativelyCompactSurfaceChart M)
    (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0}
    {B : (i : ι) → Set ((c i).coordinateClosure)}
    (J : compatibleChartJets (F := ℝ) α (fun i => (c i).coordinateClosure) B
      (fun i q => (c i).coordinates.symm q)) :
    ∃! f : M → ℝ, Continuous f ∧ ∀ i (q : (c i).coordinateClosure), f ((c i).coordinates.symm q) = (J.val i).val.1 q := by
  have hcover' (x : M) : ∃ i, x ∈ (c i).source := by
    have hx : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (c i).innerSource_subset_source hi⟩
  obtain ⟨f, hf, hfuniq⟩ := existsUnique_globalChartValue J (fun x => by
    obtain ⟨i, hx⟩ := hcover' x
    exact ⟨i, ⟨_, mapsTo_coordinateClosure_source (c i) hx⟩,
      coordinates_inverse_mem_source (c i) hx⟩)
  refine ⟨f, ⟨continuous_iff_continuousAt.2 fun x => ?_, hf⟩, fun g hg => hfuniq g hg.2⟩
  obtain ⟨i, hx⟩ := hcover' x
  have hmap := mapsTo_coordinateClosure_source (c i)
  have hcoords : ContinuousOn (c i).coordinates (c i).source :=
    (c i).chart.continuousOn_extend.mono fun y hy => by
      simpa only [OpenPartialHomeomorph.extend_source] using (c i).source_subset hy
  have hchart : ContinuousOn (fun q => domainRead (c i).coordinateClosure
      (J.val i).val.1 ((c i).coordinates q)) (c i).source :=
    (continuousOn_domainRead _ _).comp hcoords hmap
  have heq : EqOn f (fun q => domainRead (c i).coordinateClosure (J.val i).val.1 ((c i).coordinates q))
      (c i).source := by
    intro y hy
    change f y = domainRead (c i).coordinateClosure (J.val i).val.1 ((c i).coordinates y)
    rw [domainRead_of_mem _ _ (hmap hy)]
    exact (congrArg f (coordinates_inverse_mem_source (c i) hy)).symm.trans (hf i ⟨_, hmap hy⟩)
  exact ((hchart.congr heq) x hx).continuousAt ((c i).isOpen_source.mem_nhds hx)

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
set_option maxHeartbeats 1500000 in
/-- Homogeneous jet constraints impose zero value on the entire surface boundary. -/
theorem surfaceDirichletJetValue_eq_zero_at_boundary
    (c : ι → RelativelyCompactSurfaceChart M)
    (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0}
    (J : SurfaceDirichletJets α c) {f : M → ℝ}
    (hf : ∀ i (q : (c i).coordinateClosure), f ((c i).coordinates.symm q) = (J.val i).val.1 q)
    {x : M} (hx : x ∉ (𝓡∂ 2).interior M) :
    f x = 0 := by
  have hxcover : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxcover
  have hs := (c i).innerSource_subset_source hi
  let q : (c i).coordinateClosure := ⟨_, mapsTo_coordinateClosure_source (c i) hs⟩
  have he : (c i).coordinates.symm q = x := coordinates_inverse_mem_source (c i) hs
  have hb : (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M := he.symm ▸ hx
  exact (congrArg f he).symm.trans ((hf i q).trans ((J.val i).property.2.2 q hb))

omit [Fintype ι] in
set_option maxHeartbeats 1500000 in
/-- The global value is twice differentiable on the planar interior of each
chart. The closed jet norm measures the continuous extensions of its derivatives. -/
theorem contDiffOn_surfaceJetValue_coordinates
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {α : ℝ≥0}
    {B : (i : ι) → Set ((c i).coordinateClosure)}
    (J : compatibleChartJets (F := ℝ) α (fun i => (c i).coordinateClosure) B
      (fun i q => (c i).coordinates.symm q))
    {f : M → ℝ}
    (hf : ∀ i (q : (c i).coordinateClosure), f ((c i).coordinates.symm q) = (J.val i).val.1 q)
    (i : ι) :
    ContDiffOn ℝ 2 (f ∘ (c i).coordinates.symm) (c i).domain := by
  have hJ := dirichletGraph_contDiffOn α (c i).coordinateClosure isOpen_interior
    interior_subset (B i) (J.val i)
  have hs : (↑(c i).domain : Set _) ⊆ interior (c i).coordinateClosure :=
    ((c i).interior_coordinateClosure_eq_domain (hc i)).ge
  apply (hJ.mono hs).congr
  intro q hq
  have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
  rw [domainRead_of_mem _ _ hq']
  exact hf i ⟨q, hq'⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.existsUnique_continuous_surfaceJetValue
#print axioms PLaplaceGenus.DirichletHolder.surfaceDirichletJetValue_eq_zero_at_boundary
#print axioms PLaplaceGenus.DirichletHolder.contDiffOn_surfaceJetValue_coordinates
