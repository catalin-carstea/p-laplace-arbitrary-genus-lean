import SurfaceDirichletCompactValues
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Topology

namespace PLaplaceGenus.DirichletHolder

private theorem isCompact_closure_boundedContinuous_image_of_modulus
    {Z X Y : Type*} [NormedAddCommGroup Z] [MetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] [T2Space Y] (L : Z → X →ᵇ Y) (w : ℝ → ℝ)
    (hw : ContinuousAt w 0) (hw₀ : w 0 = 0)
    (S : Set Y) (hS : IsCompact S)
    (hb : ∀ z, ‖z‖ ≤ 1 → ∀ x, L z x ∈ S)
    (hm : ∀ z, ‖z‖ ≤ 1 → ∀ x y, dist (L z x) (L z y) ≤ w (dist x y)) :
    IsCompact (closure (L '' Metric.closedBall 0 1)) := by
  apply BoundedContinuousFunction.arzela_ascoli S hS
  · rintro _ x ⟨z, hz, rfl⟩
    exact hb z (mem_closedBall_zero_iff.1 hz) x
  · intro x
    refine Metric.equicontinuousAt_of_continuity_modulus (fun y : X => w (dist x y)) ?_ _ ?_
    · have hs : Tendsto (fun y : X => dist x y) (𝓝 x) (𝓝 0) := by
        simpa using (continuous_const.dist continuous_id :
          Continuous (fun y : X => dist x y)).tendsto x
      rw [← hw₀]
      exact hw.tendsto.comp hs
    · exact Eventually.of_forall fun y f => by
        obtain ⟨z, hz, hzf⟩ := f.2
        rw [← hzf]
        exact hm z (mem_closedBall_zero_iff.1 hz) x y

section Surface

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "D₀" => SurfaceDirichletJets α c
local notation "G" => ChartPlane →L[ℝ] ℝ
local notation "H" => ChartPlane →L[ℝ] G

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

private def chartDirichletReadingsL (i : ι) : D₀ →L[ℝ]
    (((c i).coordinateClosure →ᵇ ℝ) × ((c i).coordinateClosure →ᵇ G) × HolderSpace α ((c i).coordinateClosure) H) :=
  (dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure)
    {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M}).subtypeL.comp
    ((ContinuousLinearMap.proj i).comp (SurfaceDirichletJets α c).subtypeL)

/-- The compact remainder records the continuous values, gradient and Hessian, with their
maximum sup norms. Each derivative remains in its native continuous multilinear space. -/
abbrev SurfaceDirichletContinuousReadings :=
  (i : ι) → ((c i).coordinateClosure →ᵇ ℝ) × ((c i).coordinateClosure →ᵇ G) × ((c i).coordinateClosure →ᵇ H)

/-- The bounded linear projection forgetting only the Hölder seminorm. -/
def surfaceDirichletContinuousReadingsL : D₀ →L[ℝ] SurfaceDirichletContinuousReadings c := by
  apply ContinuousLinearMap.pi
  intro i
  let p := chartDirichletReadingsL (α := α) c i
  let v := (ContinuousLinearMap.fst ℝ _ _).comp p
  let d := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp p)
  let h := HolderSpace.toBoundedContinuousFunctionCLM.comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp p))
  exact v.prod (d.prod h)

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] in
@[simp] theorem surfaceDirichletContinuousReadingsL_apply (z : D₀) (i : ι) :
    surfaceDirichletContinuousReadingsL c z i =
      ((z.val i).val.1, (z.val i).val.2.1, (z.val i).val.2.2.toBoundedContinuousFunction) := rfl

include hc in
/-- The full continuous jet projection is compact on a finite atlas.
The values and gradients have uniformly Lipschitz readings on the convex
cores, and the Hessians have a uniformly Hölder modulus. -/
theorem isCompactOperator_surfaceDirichletContinuousReadingsL (hα : 0 < α) :
    IsCompactOperator (surfaceDirichletContinuousReadingsL (α := α) c) := by
  let L := surfaceDirichletContinuousReadingsL (α := α) c
  let v (i : ι) (z : D₀) := (L z i).1
  let d (i : ι) (z : D₀) := (L z i).2.1
  let h (i : ι) (z : D₀) := (L z i).2.2
  let TB : Set D₀ := Metric.closedBall 0 1
  let Cv i := closure (v i '' TB)
  let Cd i := closure (d i '' TB)
  let Ch i := closure (h i '' TB)
  have hn (z : D₀) (i : ι) : ‖(z.val i).val‖ ≤ ‖z‖ := norm_le_pi_norm z.val i
  have hD (z : D₀) (i : ι) : ‖(z.val i).val.2.1‖ ≤ ‖z‖ :=
    (norm_fst_le _).trans ((norm_snd_le _).trans (hn z i))
  have hH (z : D₀) (i : ι) : ‖(z.val i).val.2.2‖ ≤ ‖z‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (hn z i))
  have hc' (i : ι) : Convex ℝ (c i).coordinateClosure := by
    rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
    exact (c i).convex_domain.closure
  have hne (i : ι) : (interior (c i).coordinateClosure).Nonempty := by
    rw [(c i).interior_coordinateClosure_eq_domain (hc i)]
    exact (c i).domain_nonempty
  have hk (i : ι) : CompactSpace ((c i).coordinateClosure) :=
    isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
  have hcV (i : ι) : IsCompact (Cv i) := by
    let : CompactSpace (c i).coordinateClosure := hk i
    refine isCompact_closure_boundedContinuous_image_of_modulus (v i) id continuousAt_id rfl
      (Metric.closedBall 0 1) (isCompact_closedBall 0 1) ?_ ?_
    · intro z hz x
      exact mem_closedBall_zero_iff.2
        (((z.val i).val.1.norm_coe_le_norm x).trans
          ((norm_fst_le (z.val i).val).trans ((hn z i).trans hz)))
    · exact fun z hz x y =>
      ((value_lipschitzWith (c i).isCompact_coordinateClosure.isClosed (hc' i) (hne i)
        (z.val i)).dist_le_mul x y).trans
        (mul_le_of_le_one_left dist_nonneg ((hD z i).trans hz))
  have hcD (i : ι) : IsCompact (Cd i) := by
    let : CompactSpace (c i).coordinateClosure := hk i
    refine isCompact_closure_boundedContinuous_image_of_modulus (d i) id continuousAt_id rfl
      (Metric.closedBall 0 1) (isCompact_closedBall 0 1) ?_ ?_
    · intro z hz x
      exact mem_closedBall_zero_iff.2
        (((z.val i).val.2.1.norm_coe_le_norm x).trans ((hD z i).trans hz))
    · exact fun z hz x y =>
      ((first_lipschitzWith (c i).isCompact_coordinateClosure.isClosed (hc' i) (hne i)
        (z.val i)).dist_le_mul x y).trans
        (mul_le_of_le_one_left dist_nonneg ((hH z i).trans hz))
  have hcH (i : ι) : IsCompact (Ch i) := by
    let : CompactSpace (c i).coordinateClosure := hk i
    let : FiniteDimensional ℝ G := ContinuousLinearMap.finiteDimensional
    let lin : H →ₗ[ℝ] (ChartPlane →ₗ[ℝ] G) := ContinuousLinearMap.coeLM ℝ
    have hlin : Injective lin := by
      intro a b hab
      exact ContinuousLinearMap.coe_injective (show a.toLinearMap = b.toLinearMap from hab)
    let : FiniteDimensional ℝ H := FiniteDimensional.of_injective (V₂ := ChartPlane →ₗ[ℝ] G) lin hlin
    let : ProperSpace H := FiniteDimensional.proper ℝ H
    refine isCompact_closure_boundedContinuous_image_of_modulus (h i) (fun t => t ^ (α : ℝ))
      (Real.continuous_rpow_const α.coe_nonneg).continuousAt
      (Real.zero_rpow (by exact_mod_cast hα.ne'))
      (Metric.closedBall 0 1) (isCompact_closedBall 0 1) ?_ ?_
    · intro z hz x
      exact mem_closedBall_zero_iff.2
        (((z.val i).val.2.2.norm_apply_le x).trans ((hH z i).trans hz))
    · intro z hz x y
      exact ((z.val i).val.2.2.holderWith_nnnorm.dist_le x y).trans
        (mul_le_of_le_one_left (Real.rpow_nonneg dist_nonneg _) ((hH z i).trans hz))
  let CP (i : ι) := (Cv i) ×ˢ ((Cd i) ×ˢ (Ch i))
  have hCP (i : ι) : IsCompact (CP i) := (hcV i).prod ((hcD i).prod (hcH i))
  refine (isCompactOperator_iff_image_closedBall_subset_compact L.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).2 ⟨Set.pi univ CP, isCompact_univ_pi hCP, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ i _
  exact ⟨subset_closure ⟨z, hz, rfl⟩, subset_closure ⟨z, hz, rfl⟩, subset_closure ⟨z, hz, rfl⟩⟩

end Surface

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.isCompactOperator_surfaceDirichletContinuousReadingsL
