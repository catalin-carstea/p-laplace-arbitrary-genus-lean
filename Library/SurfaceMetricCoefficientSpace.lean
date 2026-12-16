import SurfaceResidualCoefficientFamily
import UniformMetricPositivity

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Matrix Topology BoundedContinuousFunction

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

variable (c : ι → RelativelyCompactSurfaceChart M) (α : ℝ≥0)

private abbrev metricFields :=
  ∀ i, Fin 2 → Fin 2 → chartCoefficientJets α (c i).coordinateClosure

local notation "E" => ChartPlane
private abbrev chartMetricJet (α : ℝ≥0) (i : ι) := chartCoefficientJets α (c i).coordinateClosure
local notation "J" i => chartMetricJet c α i

private def coefficientAtL (i : ι) (x : E) : (J i) →L[ℝ] ℝ := by
  classical
  exact if h : x ∈ (c i).coordinateClosure then
    (HolderSpace.evalCLM (α := α) (Y := ℝ) ⟨x, h⟩).comp chartCoefficientValueL
  else 0

omit [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem coefficientAtL_apply (i : ι) (x : E) (a : J i) :
    coefficientAtL c α i x a = chartCoefficientRead a x := by
  by_cases hx : x ∈ (c i).coordinateClosure
  · rw [chartCoefficientRead_of_mem _ hx]
    simp [coefficientAtL, hx]
  · simp [coefficientAtL, hx, chartCoefficientRead, domainRead]

/-- A bounded projection onto an actual first-order metric coefficient jet. -/
def metricCoefficientEntryL (i : ι) (j k : Fin 2) : metricFields c α →L[ℝ] J i :=
  let pᵢ := ContinuousLinearMap.proj (R := ℝ) (φ := fun i => Fin 2 → Fin 2 → J i) i
  let pⱼ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → J i) j
  let pₖ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => J i) k
  pₖ.comp (pⱼ.comp pᵢ)

/-- Pointwise metric evaluation as a bounded linear map on the finite
product of chart coefficient jets. -/
def metricCoefficientAtL (i : ι) (x : E) : metricFields c α →L[ℝ] Mat₂ :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k =>
    (coefficientAtL c α i x).comp (metricCoefficientEntryL c α i j k)

omit [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem metricCoefficientAtL_apply (A : metricFields c α) (i : ι) (x : E) :
    metricCoefficientAtL c α i x A = chartMetricCoefficientRead (Matrix.of (A i)) x := by
  ext j k
  exact coefficientAtL_apply c α i x (A i j k)

private def metricTransition (i j : ι) (x : E) : Mat₂ :=
  euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) x)

/-- Symmetric first-order metric fields satisfying the tensor law on each
overlap form a linear subspace of the finite chart product. -/
def surfaceMetricCoefficientSpace : Submodule ℝ (metricFields c α) where
  carrier := {A | (∀ i x, (metricCoefficientAtL c α i x A).IsSymm) ∧
    ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let P := (metricTransition c i j x)⁻¹
      metricCoefficientAtL c α j ((c i).coordinateChange (c j) x) A =
        Pᵀ * metricCoefficientAtL c α i x A * P}
  zero_mem' := by
    refine ⟨fun i x => ?_, fun i j x _ => ?_⟩
    · simp
    · simp
  add_mem' := by
    intro A B hA hB
    refine ⟨fun i x => ?_, fun i j x hx => ?_⟩
    · rw [map_add]
      exact (hA.1 i x).add (hB.1 i x)
    · dsimp only
      rw [map_add, map_add, hA.2 i j x hx, hB.2 i j x hx, mul_add, add_mul]
  smul_mem' := by
    intro a A hA
    refine ⟨fun i x => ?_, fun i j x hx => ?_⟩
    · rw [map_smul]
      exact (hA.1 i x).smul a
    · dsimp only
      rw [map_smul, map_smul, hA.2 i j x hx, mul_smul_comm, smul_mul_assoc]

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The atlas tensor law and symmetry persist under norm convergence. -/
theorem isClosed_surfaceMetricCoefficientSpace :
    IsClosed (surfaceMetricCoefficientSpace c α : Set (metricFields c α)) := by
  change IsClosed {A | (∀ i x, (metricCoefficientAtL c α i x A).IsSymm) ∧
    ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let P := (metricTransition c i j x)⁻¹
      metricCoefficientAtL c α j ((c i).coordinateChange (c j) x) A =
        Pᵀ * metricCoefficientAtL c α i x A * P}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun x => ?_
    exact isClosed_eq ((metricCoefficientAtL c α i x).continuous.matrix_transpose)
      (metricCoefficientAtL c α i x).continuous
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
      isClosed_iInter fun _ => ?_
    exact isClosed_eq (metricCoefficientAtL c α j ((c i).coordinateChange (c j) x)).continuous
      ((continuous_const.matrix_mul (metricCoefficientAtL c α i x).continuous).matrix_mul continuous_const)

instance completeSpace_surfaceMetricCoefficientSpace :
    CompleteSpace (surfaceMetricCoefficientSpace c α) :=
  (isClosed_surfaceMetricCoefficientSpace c α).completeSpace_coe

local notation "S" => surfaceMetricCoefficientSpace c α

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Joint continuity at points of a closed core uses the Hölder norm's
uniform control of values. -/
theorem continuous_metricCoefficient_closedCore (i : ι) :
    Continuous (fun p : S × (c i).coordinateClosure => metricCoefficientAtL c α i p.2 p.1.val) := by
  apply continuous_matrix
  intro j k
  have hP : Continuous (fun p : S × (c i).coordinateClosure => p.1.val i j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
  have hV := (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp
    (chartCoefficientValueL (α := α) (s := (c i).coordinateClosure)).continuous).comp hP
  have hEval := hV.eval continuous_snd
  convert hEval using 1
  funext p
  rw [metricCoefficientAtL_apply]
  simp [chartMetricCoefficientRead, chartCoefficientRead_of_mem, p.2.2]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The positive metrics form a neighborhood of every positive base metric
in the Banach space of compatible atlas coefficient jets. -/
theorem eventually_surfaceMetricCoefficient_positive (A₀ : S)
    (h₀ : ∀ i (x : (c i).coordinateClosure), (metricCoefficientAtL c α i x A₀.val).PosDef) :
    ∀ᶠ A in 𝓝 A₀, ∀ i (x : (c i).coordinateClosure), (metricCoefficientAtL c α i x A.val).PosDef := by
  apply eventually_all.mpr
  intro i
  let : CompactSpace (c i).coordinateClosure :=
    isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
  exact eventually_posDef_compactMetricFamily (fun A (x : (c i).coordinateClosure) =>
    metricCoefficientAtL c α i x A.val) A₀ (continuous_metricCoefficient_closedCore c α i)
    (Eventually.of_forall fun A x => Matrix.isHermitian_iff_isSymm.mpr (A.property.1 i x)) (h₀ i)

/-- Read an actual surface metric from a positive compatible atlas jet. -/
def surfaceMetricOfCoefficientJets (A : S)
    (hA : ∀ i (x : (c i).coordinateClosure), (metricCoefficientAtL c α i x A.val).PosDef) :
    SurfaceMetricInCharts c where
  coeff i x := metricCoefficientAtL c α i x A.val
  continuousOn i := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_metricCoefficient_closedCore c α i).comp (continuous_const.prodMk continuous_id))
  posDef i x hx := hA i ⟨x, hx⟩
  change_coordinates := A.property.2

omit [Fintype ι] in
/-- A metric whose chart entries are (C^2) on the closed cores determines
a point in the Banach space of compatible first-order metric coefficients. -/
theorem exists_surfaceMetricCoefficient_of_contDiffOn
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hα : α ≤ 1) (g : SurfaceMetricInCharts c)
    (hg : ∀ i j k, ContDiffOn ℝ 2 (fun x => g.coeff i x j k) (c i).coordinateClosure) :
    ∃ A : S, ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A.val = g.coeff i x := by
  let A (i : ι) (j k : Fin 2) := chartCoefficientOfContDiffOn
    (c i).isCompact_coordinateClosure
    (by rw [(c i).coordinateClosure_eq_closure_domain (hc i)]; exact (c i).convex_domain.closure)
    (by rw [(c i).interior_coordinateClosure_eq_domain (hc i)]; exact (c i).domain_nonempty)
    (hg i j k) hα
  have hread (i : ι) (x : (c i).coordinateClosure) : metricCoefficientAtL c α i x A = g.coeff i x := by
    rw [metricCoefficientAtL_apply]
    ext j k
    simp [chartMetricCoefficientRead, chartCoefficientRead_of_mem, x.2, A]
  have hsym (i : ι) (x : E) : (metricCoefficientAtL c α i x A).IsSymm := by
    by_cases hx : x ∈ (c i).coordinateClosure
    · rw [hread i ⟨x, hx⟩]
      exact Matrix.isHermitian_iff_isSymm.mp (g.posDef i x hx).1
    · have hz : metricCoefficientAtL c α i x A = 0 := by
        ext j k
        change coefficientAtL c α i x (A i j k) = 0
        simp [coefficientAtL, hx]
      rw [hz]
      exact Matrix.isSymm_zero
  have hcompatible : A ∈ surfaceMetricCoefficientSpace c α := by
    refine ⟨hsym, ?_⟩
    intro i j x hx P
    let q := (c i).coordinateChange (c j) x
    have hxi := (c i).overlapInterior_subset_domain (c j) (hc i) hx
    have hqj : q ∈ (c j).overlapInterior (c i) := by
      rw [← (c i).coordinateChange_image_overlapInterior (c j)]
      exact mem_image_of_mem _ hx
    have hq := (c j).overlapInterior_subset_domain (c i) (hc j) hqj
    rw [hread i ⟨x, (c i).domain_subset_coordinateClosure (hc i) hxi⟩,
      hread j ⟨q, (c j).domain_subset_coordinateClosure (hc j) hq⟩]
    exact g.change_coordinates i j x hx
  exact ⟨⟨A, hcompatible⟩, hread⟩

#print axioms isClosed_surfaceMetricCoefficientSpace
#print axioms eventually_surfaceMetricCoefficient_positive
#print axioms surfaceMetricOfCoefficientJets
#print axioms exists_surfaceMetricCoefficient_of_contDiffOn

end PLaplaceGenus.DirichletHolder
