import SurfaceHolderJets
import HolderLinearOperator
import SurfacePiola
import SurfaceDifferentials
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0} {B : (i : ι) → Set ((c i).coordinateClosure)}

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G

/-- Compatible jets with the indicated value constraints in each chart. -/
abbrev SurfaceChartJets (α : ℝ≥0) (B : (i : ι) → Set ((c i).coordinateClosure)) :=
  compatibleChartJets (F := ℝ) α (fun i => (c i).coordinateClosure) B
    (fun i x => (c i).coordinates.symm x)

local notation "J" => SurfaceChartJets c α B

include hc in
private theorem convex_core (i : ι) : Convex ℝ (c i).coordinateClosure := by
  rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
  exact (c i).convex_domain.closure

include hc in
private theorem core_interior_nonempty (i : ι) : (interior (c i).coordinateClosure).Nonempty := by
  rw [(c i).interior_coordinateClosure_eq_domain (hc i)]
  exact (c i).domain_nonempty

private def chartOfSurfaceJets (i : ι) :
    J →L[ℝ] dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure) (B i) :=
  (ContinuousLinearMap.proj i).comp (SurfaceChartJets c α B).subtypeL

/-- A scalar component of the gradient field is a bounded linear Hölder
reading of a compatible jet. -/
def surfaceJetFirstL (hα : α ≤ 1) (i : ι) (k : Fin 2) :
    J →L[ℝ] HolderSpace α (c i).coordinateClosure ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ).compHolder₂ (HolderSpace.const (e k))).comp
    ((firstHolderL hα (c i).isCompact_coordinateClosure.isClosed
      (convex_core c hc i) (core_interior_nonempty c hc i)).comp (chartOfSurfaceJets c i))

/-- A scalar component of the Hessian is a bounded linear Hölder reading. -/
def surfaceJetSecondL (i : ι) (k l : Fin 2) : J →L[ℝ] HolderSpace α (c i).coordinateClosure ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ).compHolder₂ (HolderSpace.const (e l))).comp
    (((ContinuousLinearMap.apply ℝ G).compHolder₂ (HolderSpace.const (e k))).comp
      ((secondHolderL).comp (chartOfSurfaceJets c i)))

@[simp] theorem surfaceJetFirstL_apply (hα : α ≤ 1) (i : ι) (k : Fin 2)
    (z : J) (x : (c i).coordinateClosure) :
    surfaceJetFirstL c hc hα i k z x = ((z.val i).val.2.1 x) (e k) := by
  simp [surfaceJetFirstL, chartOfSurfaceJets]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
@[simp] theorem surfaceJetSecondL_apply (i : ι) (k l : Fin 2)
    (z : J) (x : (c i).coordinateClosure) :
    surfaceJetSecondL c i k l z x = ((z.val i).val.2.2 x) (e k) (e l) := by
  simp [surfaceJetSecondL, chartOfSurfaceJets]

/-- The closed chart gradient, zero-extended outside its core. -/
def surfaceJetFirst (z : J) (i : ι) : E → G :=
  domainRead (c i).coordinateClosure (z.val i).val.2.1

/-- The closed chart Hessian, zero-extended outside its core. -/
def surfaceJetSecond (z : J) (i : ι) : E → H :=
  domainRead (c i).coordinateClosure (z.val i).val.2.2.toBoundedContinuousFunction

/-- The continuous scalar value in a chart, zero-extended outside its core. -/
def surfaceJetChartValue (z : J) (i : ι) : E → ℝ :=
  domainRead (c i).coordinateClosure (z.val i).val.1

include hc in
/-- On a chart interior the stored first derivative is the ordinary derivative. -/
theorem surfaceJetFirst_eq_fderiv (z : J) (i : ι) {x : E} (hx : x ∈ (c i).domain) :
    surfaceJetFirst c z i x = fderiv ℝ (surfaceJetChartValue c z i) x := by
  exact (dirichletGraph_fderiv α _ _ (B i) (z.val i)
    ((c i).interior_coordinateClosure_eq_domain (hc i) ▸ hx : x ∈ interior (c i).coordinateClosure)).symm

include hc in
/-- On a chart interior the gradient field has the stored Hessian as its derivative. -/
theorem surfaceJetFirst_hasFDerivAt (z : J) (i : ι) {x : E} (hx : x ∈ (c i).domain) :
    HasFDerivAt (surfaceJetFirst c z i) (surfaceJetSecond c z i x) x := by
  exact (z.val i).property.2.1 x
    ((c i).interior_coordinateClosure_eq_domain (hc i) ▸ hx : x ∈ interior (c i).coordinateClosure)

include hc in
/-- The actual second derivative of the value is exactly the stored Hessian. -/
theorem surfaceJetSecond_eq_fderiv (z : J) (i : ι) {x : E} (hx : x ∈ (c i).domain) :
    surfaceJetSecond c z i x = fderiv ℝ (fderiv ℝ (surfaceJetChartValue c z i)) x := by
  exact (dirichletGraph_secondFDeriv α _ isOpen_interior (B i) (z.val i)
    ((c i).interior_coordinateClosure_eq_domain (hc i) ▸ hx : x ∈ interior (c i).coordinateClosure)).symm

omit [T2Space M] in
include hc in
private theorem coordinateChange_contDiffAt_two (i j : ι) {x : E}
    (hx : x ∈ (c i).overlapInterior (c j)) :
    ContDiffAt ℝ 2 ((c i).coordinateChange (c j)) x := by
  have h : ContDiffOn ℝ ∞ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc i))
      (IsManifold.subset_maximalAtlas (hc j))
  exact (((h.mono ((c i).overlapInterior_subset_changeSource (c j))) x hx).contDiffAt
    (((c i).isOpen_overlapInterior (c j) (hc i)).mem_nhds hx)).of_le (by simp)

include hc in
/-- The first-derivative fields obey the chain rule on every open overlap. -/
theorem surfaceJetFirst_change_coordinates_eventuallyEq (z : J) (i j : ι) {x : E}
    (hx : x ∈ (c i).overlapInterior (c j)) :
    let φ := (c i).coordinateChange (c j)
    surfaceJetFirst c z i =ᶠ[𝓝 x]
      (fun y => (surfaceJetFirst c z j (φ y)).comp (fderiv ℝ φ y)) := by
  intro φ
  have hmem (y : E) (hy : y ∈ (c i).overlapInterior (c j)) :
      φ y ∈ (c j).overlapInterior (c i) := by
    rw [← (c i).coordinateChange_image_overlapInterior (c j)]
    exact mem_image_of_mem φ hy
  have hdom (y : E) (hy : y ∈ (c i).overlapInterior (c j)) :
      y ∈ (c i).domain ∧ φ y ∈ (c j).domain :=
    ⟨(c i).overlapInterior_subset_domain (c j) (hc i) hy,
      (c j).overlapInterior_subset_domain (c i) (hc j) (hmem y hy)⟩
  have ho := (c i).isOpen_overlapInterior (c j) (hc i)
  have huv (y : E) (hy : y ∈ (c i).overlapInterior (c j)) :
      surfaceJetChartValue c z i y = surfaceJetChartValue c z j (φ y) := by
    unfold surfaceJetChartValue
    rw [domainRead_of_mem _ _ ((c i).domain_subset_coordinateClosure (hc i) (hdom y hy).1),
      domainRead_of_mem _ _ ((c j).domain_subset_coordinateClosure (hc j) (hdom y hy).2)]
    exact (mem_compatibleChartJets_iff.mp z.property) i j _ _ (symm_coordinateChange_eq hy).symm
  filter_upwards [ho.mem_nhds hx] with y hy
  have heq : surfaceJetChartValue c z i =ᶠ[𝓝 y] surfaceJetChartValue c z j ∘ φ :=
    Filter.mem_of_superset (ho.mem_nhds hy) fun y hy => huv y hy
  have hfirstJ : HasFDerivAt (surfaceJetChartValue c z j) (surfaceJetFirst c z j (φ y)) (φ y) :=
    (z.val j).property.1 _ ((c j).interior_coordinateClosure_eq_domain (hc j) ▸ (hdom y hy).2)
  have hcomp := hfirstJ.comp y
    ((coordinateChange_contDiffAt_two c hc i j hy).differentiableAt (by norm_num)).hasFDerivAt
  have h := hcomp.congr_of_eventuallyEq heq
  exact (surfaceJetFirst_eq_fderiv c hc z i (hdom y hy).1).trans h.fderiv

/-- Read the gradient as the coordinate covector of the first jet. -/
def surfaceJetCovector (z : J) (i : ι) (x : E) : Covector :=
  fun k => surfaceJetFirst c z i x (e k)

private theorem covector_eq_ofLp_adjoint_one (L : G) :
    WithLp.ofLp (L.adjoint 1) = fun i => L (e i) := by
  funext i
  rw [← EuclideanSpace.inner_basisFun_real, ContinuousLinearMap.adjoint_inner_left]
  simp

include hc in
/-- The first jet's scalar components transform as a covector. -/
theorem surfaceJetCovector_change_coordinates (z : J) (i j : ι) {x : E}
    (hx : x ∈ (c i).overlapInterior (c j))
    (hdet : (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) x)).det ≠ 0) :
    let φ := (c i).coordinateChange (c j)
    let D := euclideanJacobian (fderiv ℝ φ x)
    surfaceJetCovector c z j (φ x) = D⁻¹ᵀ *ᵥ surfaceJetCovector c z i x := by
  intro φ D
  have hchain := (surfaceJetFirst_change_coordinates_eventuallyEq c hc z i j hx).eq_of_nhds
  change surfaceJetFirst c z i x = (surfaceJetFirst c z j (φ x)).comp (fderiv ℝ φ x) at hchain
  unfold surfaceJetCovector
  rw [hchain, ← covector_eq_ofLp_adjoint_one, ← covector_eq_ofLp_adjoint_one, ContinuousLinearMap.adjoint_comp]
  exact ofLp_eq_invTranspose_mulVec_adjoint _ _ hdet

include hc in
/-- The Hessian change of coordinates includes the usual second derivative
of the chart transition in addition to the bilinear pullback term. -/
theorem surfaceJetSecond_change_coordinates (z : J) (i j : ι) {x : E}
    (hx : x ∈ (c i).overlapInterior (c j)) (u v : E) :
    let φ := (c i).coordinateChange (c j)
    let D := fderiv ℝ φ x
    surfaceJetSecond c z i x u v =
      surfaceJetSecond c z j (φ x) (D u) (D v) +
        surfaceJetFirst c z j (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) := by
  intro φ D
  have hxi : x ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hx
  have hxj : φ x ∈ (c j).domain := (c j).overlapInterior_subset_domain (c i) (hc j) (by
    rw [← (c i).coordinateChange_image_overlapInterior (c j)]
    exact mem_image_of_mem φ hx)
  have hφ : ContDiffAt ℝ 2 φ x := coordinateChange_contDiffAt_two c hc i j hx
  have hj := (surfaceJetFirst_hasFDerivAt c hc z j hxj).comp x
    (hφ.differentiableAt (by norm_num)).hasFDerivAt
  have hD := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hchain := (hj.clm_comp hD).congr_of_eventuallyEq
    (surfaceJetFirst_change_coordinates_eventuallyEq c hc z i j hx)
  have heq := (surfaceJetFirst_hasFDerivAt c hc z i hxi).unique hchain
  have h := DFunLike.congr_fun (DFunLike.congr_fun heq u) v
  simpa [D, Function.comp_def, add_comm] using h

/-- Remove homogeneous boundary constraints without changing any stored field. -/
def surfaceDirichletJetsToSurfaceJets :
    SurfaceDirichletJets α c →L[ℝ] SurfaceJets α c := by
  let D : SurfaceDirichletJets α c →L[ℝ]
      ChartJets (F := ℝ) α (fun i => (c i).coordinateClosure) (fun _ => ∅) :=
    ContinuousLinearMap.pi fun i =>
      ((dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure)
        {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M}).subtypeL.codRestrict
          (dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure) ∅)
          (fun z => ⟨z.property.1, z.property.2.1, by simp⟩)).comp
      ((ContinuousLinearMap.proj i).comp (SurfaceDirichletJets α c).subtypeL)
  refine D.codRestrict (SurfaceJets α c) ?_
  intro z
  have h := mem_compatibleChartJets_iff.mp z.property
  exact mem_compatibleChartJets_iff.mpr fun i j x y hxy => h i j x y hxy

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
@[simp] theorem surfaceDirichletJetsToSurfaceJets_apply_reading
    (z : SurfaceDirichletJets α c) (i : ι) :
    (((surfaceDirichletJetsToSurfaceJets c) z).val i).val = (z.val i).val := rfl

section

variable [Fintype ι]

private abbrev ChartJetComponent (i : ι) :=
  ↥(dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure) (B i))

/-- The compatible jet space carries the norm of its finite chart product. -/
instance normedAddCommGroup_surfaceChartJets : NormedAddCommGroup J := by
  let Q (i : ι) := ChartJetComponent c (α := α) (B := B) i
  letI : ∀ i, NormedAddCommGroup (Q i) := fun i => normedAddCommGroup_dirichletGraph α _ _ _
  letI : ∀ i, Module ℝ (Q i) := fun i => (dirichletGraph (F := ℝ) α _ _ (B i)).module
  letI : Module ℝ ((i : ι) → Q i) := Pi.module ι Q ℝ
  exact @Submodule.normedAddCommGroup ℝ ((i : ι) → Q i) _ _ (Pi.module ι Q ℝ) (SurfaceChartJets c α B)

/-- Scalar multiplication uses the same jet norm. -/
instance normedSpace_surfaceChartJets : NormedSpace ℝ J := by
  let Q (i : ι) := ChartJetComponent c (α := α) (B := B) i
  letI : ∀ i, NormedAddCommGroup (Q i) := fun i => normedAddCommGroup_dirichletGraph α _ _ _
  letI : ∀ i, NormedSpace ℝ (Q i) := fun i => normedSpace_dirichletGraph α _ _ _
  letI : ∀ i, Module ℝ (Q i) := fun i => (dirichletGraph (F := ℝ) α _ _ (B i)).module
  letI : Module ℝ ((i : ι) → Q i) := Pi.module ι Q ℝ
  let ns : NormedSpace ℝ ((i : ι) → Q i) := Pi.normedSpace
  refine { toModule := (SurfaceChartJets c α B).module, norm_smul_le := ?_ }
  intro t z
  let zQ : (i : ι) → Q i := z.val
  have h := ns.norm_smul_le t zQ
  exact h

end

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceJetFirstL
#print axioms PLaplaceGenus.DirichletHolder.surfaceJetSecondL
#print axioms PLaplaceGenus.DirichletHolder.surfaceJetFirst_eq_fderiv
#print axioms PLaplaceGenus.DirichletHolder.surfaceJetSecond_eq_fderiv

#print axioms PLaplaceGenus.DirichletHolder.surfaceJetCovector_change_coordinates
#print axioms PLaplaceGenus.DirichletHolder.surfaceJetSecond_change_coordinates

#print axioms PLaplaceGenus.DirichletHolder.surfaceDirichletJetsToSurfaceJets
