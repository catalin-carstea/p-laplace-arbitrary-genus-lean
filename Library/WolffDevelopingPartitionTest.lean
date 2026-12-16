import WolffDevelopingBranchTest
import WolffDevelopingWeakPartition
import WolffDevelopingAtlasSubdomain
import SurfacePartition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Set Function TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions Topology BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] [SigmaCompactSpace M] [Fintype ι]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [SigmaCompactSpace M] [Fintype ι] in
/-- Differentiating a finite sum of the scalar smooth tests. -/
private theorem mfderiv_partition_finsetSum
    {g : ι → M → ℝ} (hg : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (g i))
    (s : Finset ι) (x : M) (v : TangentSpace I x) :
    (show ℝ from Dₘ (fun y => ∑ i ∈ s, g i y) x v) =
      ∑ i ∈ s, (show ℝ from Dₘ (g i) x v) := by
  classical
  have hSmoothSum (t : Finset ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ j ∈ t, g j y) := by
    induction t using Finset.induction_on with
    | empty => simpa using (contMDiff_const (c := (0 : ℝ)))
    | @insert j t hj ht =>
      have heq : (fun y => ∑ k ∈ insert j t, g k y) =
          g j + fun y => ∑ k ∈ t, g k y := funext fun y => Finset.sum_insert hj
      rw [heq]
      exact (hg j).add ht
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mfderiv_const]
    rfl
  | @insert i s hi ih =>
    have hsplit : (fun y => ∑ j ∈ insert i s, g j y) =
        g i + fun y => ∑ j ∈ s, g j y := by
      funext y
      exact Finset.sum_insert hi
    have h₁ := (((hg i) x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ := (((hSmoothSum s) x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hAdd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) (h₁.add h₂).mfderiv
    calc
      _ = (show ℝ from Dₘ (g i + fun y => ∑ j ∈ s, g j y) x v) := by
        exact congrArg (fun f : M → ℝ => (show ℝ from Dₘ f x v)) hsplit
      _ = (show ℝ from Dₘ (g i) x v) + (show ℝ from Dₘ (fun y => ∑ j ∈ s, g j y) x v) :=
        hAdd
      _ = _ := (congrArg ((show ℝ from Dₘ (g i) x v) + ·) ih).trans (Finset.sum_insert hi).symm

omit [MeasurableSpace M] [BorelSpace M] in
/-- Cut a compact manifold test into smooth tests supported on the exact
inverse sheets. The derivatives of the cutoffs cancel because the sum of the
localized tests equals the original test as a function on the ambient manifold. -/
theorem exists_developingPartition_compactTests
    {D : Opens M} (e : ι → OpenPartialHomeomorph M E)
    (hCov : (D : Set M) ⊆ ⋃ i, (e i).source)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hsmooth : ∀ i (g : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
       ContDiffOn ℝ ∞ (g ∘ (e i).symm) (e i).target)
    (φ : SurfaceCompactSmoothTests (D : Set M)) :
    ∃ (ρ : SmoothPartitionOfUnity ι I M (tsupport φ.val))
      (f : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (∀ i, tsupport (fun y => ρ i y * φ.val y) ⊆ (e i).source) ∧
      (∀ i, EqOn (f i) ((fun y => ρ i y * φ.val y) ∘ (e i).symm) (e i).target) ∧
      (∀ x (v : TangentSpace I x), ∑ i, (show ℝ from Dₘ (fun y => ρ i y * φ.val y) x v) = (show ℝ from Dₘ φ.val x v)) ∧
      ∀ i x (v : TangentSpace I x), x ∈ (e i).source →
      fderiv ℝ (f i : E → ℝ) (κ x) (Dκ κ x v) =
        ρ i x * (show ℝ from Dₘ φ.val x v) + φ.val x * (show ℝ from Dₘ (ρ i) x v) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_tsupport (f := φ.val))
    (fun i => (e i).source) (fun i => (e i).open_source) (φ.property.2.2.trans hCov)
  let g (i : ι) (x : M) := ρ i x * φ.val x
  have hg (i : ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (g i) := (ρ i).contMDiff.mul φ.property.1
  have hgs (i : ι) : tsupport (g i) ⊆ (e i).source :=
    (tsupport_mul_subset_left (f := ρ i) (g := φ.val)).trans (hρ i)
  have hgc (i : ι) : HasCompactSupport (g i) := φ.property.2.1.mul_left
  choose f hf using fun i => exists_developingBranch_compactTest (e i) (g i) (hgc i) (hgs i)
    (hsmooth i (g i) (hg i)) ⟨(e i).target, (e i).open_target⟩ rfl
  refine ⟨ρ, f, hgs, hf, ?_, ?_⟩
  · have hgSum : (fun y => ∑ i, g i y) = φ.val := by
      funext y
      by_cases hy : y ∈ tsupport φ.val
      · have hone : ∑ i, ρ i y = 1 := by
          simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hy
        simp [g, ← Finset.sum_mul, hone]
      · have hz : φ.val y = 0 := by by_contra h; exact hy (subset_tsupport _ h)
        simp [g, hz]
    intro x v
    rw [← mfderiv_partition_finsetSum hg Finset.univ x v, hgSum]; rfl
  · intro i x v hx
    have hkx := (hκ x).mdifferentiableAt (by simp)
    have hchain := developingBranch_compactTest_mfderiv (e i) κ (he i)
      (f i).contDiff (hf i) hx hkx
    have h₁ := (((ρ i).contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ := ((φ.property.1 x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) hchain).symm.trans
      (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) (h₁.mul h₂).mfderiv)

#print axioms exists_developingPartition_compactTests
end PLaplaceGenus.Wolff
