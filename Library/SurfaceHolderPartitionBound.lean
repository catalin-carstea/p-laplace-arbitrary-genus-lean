import SurfaceHolderApproximationGeometry
import HolderSupportedProduct
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Finset Function Metric TauCeti
open scoped NNReal ContDiff Manifold BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- A fixed subordinate partition glues chart functions with uniform
Hölder bounds on each complete closed core. The constants of the glued
readings depend on the chart bounds and partition, uniformly in the
particular representatives. -/
theorem exists_surfaceHolderPartition_bound
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {α : ℝ≥0} (hα : α ≤ 1) (A B : ι → ℝ≥0) :
    ∃ K : ι → ℝ≥0, ∀ (g : ι → E → ℝ),
      (∀ j, HolderWith (A j) α (g j)) → (∀ j x, |g j x| ≤ B j) →
      ∀ i, HolderOnWith (K i) α
        (fun x => ∑ j, ρ j ((c i).coordinates.symm x) *
          g j ((c j).coordinates ((c i).coordinates.symm x))) (c i).coordinateClosure := by
  classical
  let D (i : ι) := (c i).coordinateClosure
  let W (i j : ι) : E → ℝ := ρ j ∘ (c i).coordinates.symm
  let C (i j : ι) : E → E := (c j).coordinates ∘ (c i).coordinates.symm
  let S (i j : ι) : Set E := D i ∩ (c i).coordinates.symm ⁻¹' tsupport (ρ j)
  have hS (i j : ι) : IsCompact (S i j) := by
    let : CompactSpace (D i) := isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
    let s : Set (D i) := (fun x => (c i).coordinates.symm (x : E)) ⁻¹' tsupport (ρ j)
    have hcont : Continuous (fun x : D i => (c i).coordinates.symm (x : E)) :=
      ((c i).chart.continuousOn_extend_symm.mono (c i).coordinateClosure_subset_extendedTarget).domRestrict
    have hs : IsCompact s := ((isClosed_tsupport (f := ρ j)).preimage hcont).isCompact
    convert hs.image continuous_subtype_val using 1
    ext x
    simp [S, s, and_comm]
  have hLipW (i j : ι) : ∃ L, LipschitzOnWith L (W i j) (D i) :=
    (c i).exists_lipschitzOnWith_reading_of_contMDiffAt (hc i)
      (c i).isCompact_coordinateClosure (c i).coordinateClosure_subset_extendedTarget
      (fun q _ => ((ρ j).contMDiff.of_le (by simp)).contMDiffAt)
  have hLipC (i j : ι) : ∃ L, LipschitzOnWith L (C i j) (S i j) := by
    apply (c i).exists_lipschitzOnWith_reading_of_contMDiffAt (hc i) (hS i j)
    · exact inter_subset_left.trans (c i).coordinateClosure_subset_extendedTarget
    intro q hq
    exact (c j).chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas (hc j))
      ((c j).source_subset (hρ j hq.2))
  choose Lw hLw using hLipW
  choose Lc hLc using hLipC
  let P (i j : ι) : ℝ≥0 := Lw i j + 2
  let Q (i j : ι) : ℝ≥0 := A j * Lc i j ^ (α : ℝ)
  refine ⟨fun i => ∑ j, (P i j * B j + Q i j), fun g hg hgB i => ?_⟩
  have hterm (j : ι) : HolderOnWith (P i j * B j + Q i j) α
      (fun x => W i j x * g j (C i j x)) (D i) := by
    have hwabs (x : E) (_ : x ∈ D i) : |W i j x| ≤ 1 := by
      change |ρ j ((c i).coordinates.symm x)| ≤ 1
      rw [abs_of_nonneg (ρ.nonneg _ _)]
      exact ρ.le_one _ _
    have hw : HolderOnWith (P i j) α (W i j) (D i) := by
      have ht := (hLw i j).holderOnWith_of_norm_le (M := 1)
        (fun x hx => by simpa only [Real.norm_eq_abs, NNReal.coe_one] using hwabs x hx) hα
      simpa only [P, mul_one] using ht
    have hcomp : HolderOnWith (Q i j) α (g j ∘ C i j) (S i j) := by
      simpa only [Q, mul_one] using (hg j).comp_holderOnWith (hLc i j).holderOnWith
    exact holderOnWith_supported_mul (S := S i j) hw (fun x _ => hgB j (C i j x)) hwabs
      (fun x hx hwx => ⟨hx, subset_tsupport _ hwx⟩) hcomp
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  change dist (∑ j, W i j x * g j (C i j x)) (∑ j, W i j y * g j (C i j y)) ≤ _
  rw [Real.dist_eq, ← sum_sub_distrib, NNReal.coe_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  simpa only [Real.dist_eq] using (hterm j).dist_le hx hy

#print axioms exists_surfaceHolderPartition_bound

end PLaplaceGenus.DirichletHolder
