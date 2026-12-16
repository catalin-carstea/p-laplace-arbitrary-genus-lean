import SurfaceHolderPartitionBound
import HolderSmoothApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section

open Set Finset TauCeti
open scoped NNReal ContDiff Manifold BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- Compatible scalar Hölder readings admit uniform approximation by globally
smooth functions, obtained from norm-controlled chart approximations. -/
theorem exists_surfaceHolder_smoothApproximation
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    (F : SurfaceHolder c α) :
    ∃ K : ι → ℝ≥0, ∀ {ε : ℝ}, 0 < ε →
      ∃ g : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧
        (∀ i, HolderOnWith (K i) α (g ∘ (c i).coordinates.symm) (c i).coordinateClosure) ∧
        ∀ x, dist (g x) (surfaceHolderValue c hcover F x) ≤ ε / 2 := by
  classical
  let N (i : ι) := ‖F.val i‖₊
  obtain ⟨K, hK⟩ := exists_surfaceHolderPartition_bound hc ρ hρ
    (show α ≤ 1 by exact_mod_cast hα₁) N N
  refine ⟨K, fun {ε} hε => ?_⟩
  let f (i : ι) := domainRead (c i).coordinateClosure (fun q => F.val i q)
  have hf (i : ι) : HolderOnWith ‖F.val i‖₊ α (f i) (c i).coordinateClosure := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    simp only [f, domainRead_of_mem _ _ hx, domainRead_of_mem _ _ hy]
    exact (F.val i).holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  have hB (i : ι) (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ (c i).coordinateClosure) :
      |f i q| ≤ ‖F.val i‖ := by
    rw [← Real.norm_eq_abs, show f i q = F.val i ⟨q, hq⟩ from domainRead_of_mem _ _ hq]
    exact (F.val i).norm_apply_le _
  choose g hgSmooth hgHolder hgBound hgApprox using fun i =>
    exists_smooth_holder_approximation_on hα hα₁ (hf i) (norm_nonneg (F.val i)) (hB i)
      (half_pos hε)
  let gi (i : ι) := g i ∘ (c i).coordinates
  have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => ∑ i, ρ i x * gi i x) := by
    have hSmooth := ρ.contMDiff_finsum_smul (g := gi) (n := ⊤) (fun i x hx =>
      (hgSmooth i).contDiffAt.contMDiffAt.comp x
        ((c i).chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas (hc i))
          ((c i).source_subset (hρ i hx))))
    simpa only [finsum_eq_sum_of_fintype, smul_eq_mul] using hSmooth
  refine ⟨_, hgs, hK g hgHolder hgBound, fun x => ?_⟩
  let u := surfaceHolderValue c hcover F x
  have hsum : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hpoint (i : ι) : |ρ i x * (gi i x - u)| ≤ ρ i x * (ε / 2) := by
    by_cases hi : ρ i x = 0
    · simp [hi]
    have hx : x ∈ (c i).source := hρ i (subset_tsupport _ hi)
    have hq : (c i).coordinates x ∈ (c i).coordinateClosure :=
      ⟨x, subset_closure hx, rfl⟩
    have hl : (c i).coordinates.symm ((c i).coordinates x) = x :=
      (c i).coordinates.left_inv (by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hx)
    have hu : u = f i ((c i).coordinates x) := by
      have he := surfaceHolderValue_apply_coordinates c hcover F i ⟨_, hq⟩
      rw [hl] at he
      simp only [f, domainRead_of_mem _ _ hq]
      exact he
    rw [abs_mul, abs_of_nonneg (ρ.nonneg i x), hu, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (hgApprox i _ hq).le (ρ.nonneg i x)
  change dist (∑ i, ρ i x * gi i x) u ≤ _
  rw [Real.dist_eq, show (∑ i, ρ i x * gi i x) - u =
    ∑ i, ρ i x * (gi i x - u) by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]]
  calc
    |∑ i, ρ i x * (gi i x - u)| ≤ ∑ i, |ρ i x * (gi i x - u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ρ i x * (ε / 2) := sum_le_sum (fun i _ => hpoint i)
    _ = ε / 2 := by rw [← sum_mul, hsum, one_mul]

#print axioms exists_surfaceHolder_smoothApproximation

end PLaplaceGenus.DirichletHolder
