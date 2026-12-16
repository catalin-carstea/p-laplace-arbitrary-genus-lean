import SurfaceMetricCoefficientSpace

noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold NNReal Topology

namespace PLaplaceGenus.DirichletHolder

/-- On a closed core with dense interior, the values determine the
first-order Hölder jet and therefore its full norm. -/
theorem chartCoefficient_eq_of_coreValues
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} {K : Set E} (hK : closure (interior K) = K)
    {a b : chartCoefficientJets α K} (h : ∀ x : K, a.val.1 x = b.val.1 x) :
    a = b := by
  have hValues : a.val.1 = b.val.1 := HolderSpace.ext h
  let U : Set K := {x | (x : E) ∈ interior K}
  have hImage : Subtype.val '' U = interior K := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,interior_subset hx⟩,hx,rfl⟩
  have hDeriv : EqOn (fun x : K => a.val.2 x) (fun x : K => b.val.2 x) U := by
    intro x hx
    have ha := chartCoefficient_hasFDerivAt a hx
    have hb := chartCoefficient_hasFDerivAt b hx
    rw [hValues] at ha
    exact ha.unique hb
  have hClosed : IsClosed {x : K | a.val.2 x = b.val.2 x} :=
    isClosed_eq a.val.2.continuous b.val.2.continuous
  have hAll (x : K) : x ∈ closure U := by
    rw [closure_subtype,hImage,hK]
    exact x.property
  exact Subtype.ext (Prod.ext hValues (HolderSpace.ext fun x => closure_minimal hDeriv hClosed (hAll x)))

open RelativelyCompactSurfaceChart

/-- Closing the cores supplies a canonical atlas coefficient jet for
every compatible smooth metric. The choice of proof of smoothness
does not change any coefficient or its norm. -/
theorem existsUnique_surfaceMetricCoefficient_of_contDiffOn
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {α : ℝ≥0} (hα : α ≤ 1) (g : SurfaceMetricInCharts c)
    (hg : ∀ i j k, ContDiffOn ℝ 2 (fun x => g.coeff i x j k) (c i).coordinateClosure) :
    ∃! A : surfaceMetricCoefficientSpace c α,
      ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A.val = g.coeff i x := by
  obtain ⟨A,hA⟩ := exists_surfaceMetricCoefficient_of_contDiffOn c α hc hα g hg
  refine ⟨A,hA,?_⟩
  intro B hB
  apply Subtype.ext
  funext i j k
  have hK : closure (interior (c i).coordinateClosure) = (c i).coordinateClosure := calc
    _ = closure ((c i).domain : Set ChartPlane) :=
      congrArg closure ((c i).interior_coordinateClosure_eq_domain (hc i))
    _ = _ := ((c i).coordinateClosure_eq_closure_domain (hc i)).symm
  apply chartCoefficient_eq_of_coreValues hK
  intro x
  have hEval := congrArg (fun G : Mat₂ => G j k) ((hB i x).trans (hA i x).symm)
  simpa only [metricCoefficientAtL_apply, chartMetricCoefficientRead,
    Matrix.of_apply, chartCoefficientRead_of_mem _ x.property] using hEval

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.chartCoefficient_eq_of_coreValues
#print axioms PLaplaceGenus.DirichletHolder.existsUnique_surfaceMetricCoefficient_of_contDiffOn
