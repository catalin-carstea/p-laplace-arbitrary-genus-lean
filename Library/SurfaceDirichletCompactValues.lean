import SurfaceJetReadings
import ConvexHolderReadings
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Topology

namespace PLaplaceGenus.DirichletHolder

section FiniteProduct

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ι → Type*} [∀ i, MetricSpace (K i)]

/-- A collection of bounded continuous readings has relatively compact image
of the unit ball if the readings are uniformly bounded and Lipschitz there. -/
theorem isCompactOperator_pi_boundedContinuous_of_unitBallLipschitz
    (hK : ∀ i, CompactSpace (K i))
    (L : X →L[ℝ] ((i : ι) → K i →ᵇ ℝ))
    (hb : ∀ z, ‖z‖ ≤ 1 → ∀ i, ‖L z i‖ ≤ 1)
    (hLip : ∀ z, ‖z‖ ≤ 1 → ∀ i (x y : K i), dist (L z i x) (L z i y) ≤ dist x y) :
    IsCompactOperator L := by
  let A (i : ι) : Set (K i →ᵇ ℝ) := (fun z => L z i) '' Metric.closedBall 0 1
  have hA (i : ι) : IsCompact (closure (A i)) := by
    let : CompactSpace (K i) := hK i
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 1)
      (isCompact_closedBall 0 1)
    · rintro _ x ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2
        ((BoundedContinuousFunction.norm_coe_le_norm (L z i) x).trans
          (hb z (mem_closedBall_zero_iff.1 hz) i))
    · intro x
      refine Metric.equicontinuousAt_of_continuity_modulus (fun y : K i => dist x y) ?_ _ ?_
      · simpa using (continuous_const.dist continuous_id : Continuous (fun y : K i => dist x y)).tendsto x
      · exact Eventually.of_forall fun y f => by
          obtain ⟨z, hz, hzf⟩ := f.2
          change dist (f.val x) (f.val y) ≤ dist x y
          rw [← hzf]
          exact hLip z (mem_closedBall_zero_iff.1 hz) i x y
  refine (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).2 ⟨Set.pi univ (fun i => closure (A i)), isCompact_univ_pi hA, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ i _
  exact subset_closure ⟨z, hz, rfl⟩

end FiniteProduct

section Surface

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "D₀" => SurfaceDirichletJets α c

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

/-- The lower-order space records the continuous value on every closed chart
core, with the finite product supremum norm. -/
abbrev SurfaceChartValues :=
  (i : ι) → (c i).coordinateClosure →ᵇ ℝ

/-- The homogeneous Dirichlet jet's value fields, forgetting its first and
second derivative fields. -/
def surfaceDirichletValuesL : D₀ →L[ℝ] SurfaceChartValues c :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.fst ℝ _ _).comp
      ((dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure)
        {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M}).subtypeL.comp
        ((ContinuousLinearMap.proj i).comp (SurfaceDirichletJets α c).subtypeL))

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] in
@[simp] theorem surfaceDirichletValuesL_apply (z : D₀) (i : ι) :
    surfaceDirichletValuesL c z i = (z.val i).val.1 := rfl

include hc in
/-- On the compact convex chart cores, the value map of Dirichlet jets is
compact. Bounded first jets give a common Lipschitz bound on each core. -/
theorem isCompactOperator_surfaceDirichletValuesL :
    IsCompactOperator (surfaceDirichletValuesL (α := α) c) := by
  have hK (i : ι) : CompactSpace (c i).coordinateClosure :=
    isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
  have hnorm (z : D₀) (i : ι) : ‖(z.val i).val‖ ≤ ‖z‖ := by
    change ‖z.val i‖ ≤ ‖z.val‖
    exact norm_le_pi_norm z.val i
  have hb (z : D₀) (hz : ‖z‖ ≤ 1) (i : ι) :
      ‖surfaceDirichletValuesL (α := α) c z i‖ ≤ 1 := by
    change ‖(z.val i).val.1‖ ≤ 1
    exact (norm_fst_le _).trans ((hnorm z i).trans hz)
  have hLip (z : D₀) (hz : ‖z‖ ≤ 1) (i : ι) (x y : (c i).coordinateClosure) :
      dist (surfaceDirichletValuesL (α := α) c z i x) (surfaceDirichletValuesL (α := α) c z i y) ≤ dist x y := by
    change dist ((z.val i).val.1 x) ((z.val i).val.1 y) ≤ dist x y
    have hs := (c i).isCompact_coordinateClosure.isClosed
    have hc' : Convex ℝ (c i).coordinateClosure := by
      rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
      exact (c i).convex_domain.closure
    have hne : (interior (c i).coordinateClosure).Nonempty := by
      rw [(c i).interior_coordinateClosure_eq_domain (hc i)]
      exact (c i).domain_nonempty
    have hL := value_lipschitzWith hs hc' hne (z.val i)
    have hD : ‖(z.val i).val.2.1‖ ≤ 1 :=
      (norm_fst_le _).trans ((norm_snd_le _).trans ((hnorm z i).trans hz))
    exact (hL.dist_le_mul x y).trans (mul_le_of_le_one_left dist_nonneg hD)
  exact isCompactOperator_pi_boundedContinuous_of_unitBallLipschitz
    (X := D₀) (K := fun i => (c i).coordinateClosure) hK
    (surfaceDirichletValuesL (α := α) c) hb hLip

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- With a covering atlas, the compact value norm is exactly the uniform
norm of the continuous global function represented by the jet. -/
theorem norm_surfaceDirichletValuesL_eq_of_globalValue
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (z : D₀) (f : M →ᵇ ℝ)
    (hf : ∀ i (x : (c i).coordinateClosure), f ((c i).coordinates.symm x) = (z.val i).val.1 x) :
    ‖surfaceDirichletValuesL c z‖ = ‖f‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2
    intro i
    apply (BoundedContinuousFunction.norm_le (f := surfaceDirichletValuesL c z i) (norm_nonneg f)).2
    intro x
    change ‖(z.val i).val.1 x‖ ≤ ‖f‖
    rw [← hf i x]
    exact f.norm_coe_le_norm _
  · apply (BoundedContinuousFunction.norm_le (f := f) (norm_nonneg _)).2
    intro x
    have hx : x ∈ ⋃ i, (c i).innerSource := hcover.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hxs := (c i).innerSource_subset_source hi
    let y : (c i).coordinateClosure := ⟨(c i).coordinates x, ⟨x, subset_closure hxs, rfl⟩⟩
    have hcoord : x ∈ (c i).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxs
    have hxy : (c i).coordinates.symm y = x := (c i).coordinates.left_inv hcoord
    have hread : f x = surfaceDirichletValuesL c z i y := by
      change f x = (z.val i).val.1 y
      rw [← hf i y, hxy]
    rw [hread]
    exact ((surfaceDirichletValuesL c z i).norm_coe_le_norm y).trans
      (norm_le_pi_norm (surfaceDirichletValuesL c z) i)

end Surface

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.isCompactOperator_pi_boundedContinuous_of_unitBallLipschitz
#print axioms PLaplaceGenus.DirichletHolder.isCompactOperator_surfaceDirichletValuesL

#print axioms PLaplaceGenus.DirichletHolder.norm_surfaceDirichletValuesL_eq_of_globalValue
