import TauAdapterDirectMethod
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Set Bornology NormedSpace
open scoped NNReal

namespace PLaplaceGenus

section ReflexiveProduct

variable {ι : Type*} [Fintype ι] (E : ι → Type*)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

private noncomputable def liftDual (i : ι) : StrongDual ℝ (E i) →L[ℝ] StrongDual ℝ (∀ i, E i) :=
  ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.proj i)

/-- A finite product of reflexive spaces is reflexive. -/
theorem pi_double_dual_surjective
    (h : ∀ i, Function.Surjective (inclusionInDoubleDual ℝ (E i))) :
    Function.Surjective (inclusionInDoubleDual ℝ (∀ i, E i)) := by
  classical
  intro F
  let G : ∀ i, StrongDual ℝ (StrongDual ℝ (E i)) := fun i => F.comp (liftDual E i)
  choose x hx using fun i => h i (G i)
  refine ⟨x, ?_⟩
  ext f
  change f x = F f
  have hf : f = ∑ i, liftDual E i (f.comp (ContinuousLinearMap.single ℝ E i)) := by
    ext v
    symm
    simpa [liftDual] using ContinuousLinearMap.sum_comp_single ℝ E f v
  calc
    f x = ∑ i, (f.comp (ContinuousLinearMap.single ℝ E i)) (x i) :=
      (ContinuousLinearMap.sum_comp_single ℝ E f x).symm
    _ = ∑ i, F (liftDual E i (f.comp (ContinuousLinearMap.single ℝ E i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have := congrArg (fun z : StrongDual ℝ (StrongDual ℝ (E i)) => z (f.comp (ContinuousLinearMap.single ℝ E i))) (hx i)
      simpa [G, NormedSpace.dual_def] using this
    _ = F f := by rw [← map_sum, ← hf]

end ReflexiveProduct

/-- A finite sum of powers of gradient norms attains a minimum on an affine
gradient class. Each component may use a different gradient space. -/
theorem exists_minimal_finite_gradient_energy
    {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (hreflexive : ∀ i, Function.Surjective (inclusionInDoubleDual ℝ (F i)))
    (gradient : Z →L[ℝ] (∀ i, F i)) {C : ℝ≥0}
    (hpoincare : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖gradient z‖)
    (a : ∀ i, F i) {p : ℝ} (hp : 1 < p) :
    ∃ z : Z, ∀ w : Z,
      (∑ i, ‖a i + gradient z i‖ ^ p / p) ≤ ∑ i, ‖a i + gradient w i‖ ^ p / p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let energy (v : ∀ i, F i) := ∑ i, ‖v i‖ ^ p
  have hcontinuous : Continuous energy := by
    exact continuous_finsetSum _ fun i _ =>
      (Real.continuous_rpow_const hp₀.le).comp (continuous_apply i).norm
  have hnormPow (i : ι) : ConvexOn ℝ (univ : Set (F i)) (fun v => ‖v‖ ^ p) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    have htri := (convexOn_norm (convex_univ : Convex ℝ (univ : Set (F i)))).2
      (mem_univ x) (mem_univ y) hr hs hrs
    refine (Real.rpow_le_rpow (norm_nonneg _) htri hp₀.le).trans ?_
    exact (convexOn_rpow hp.le).2 (norm_nonneg x) (norm_nonneg y) hr hs hrs
  have henergy : ConvexOn ℝ univ energy := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    simp only [energy, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (hnormPow i).2 (mem_univ (x i)) (mem_univ (y i)) hr hs hrs
  have henergy₀ (v : ∀ i, F i) : 0 ≤ energy v :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  have hbdd : IsBounded {v | energy v ≤ energy a} := by
    classical
    let R := (energy a) ^ p⁻¹
    have hR : 0 ≤ R := Real.rpow_nonneg (henergy₀ _) _
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 R) ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    have hi : ‖v i‖ ^ p ≤ energy v :=
      Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (v j)) p) (Finset.mem_univ i)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (v i)) p)
      (hi.trans (show energy v ≤ energy a from hv)) (inv_nonneg.mpr hp₀.le)
    simpa only [Real.rpow_rpow_inv (norm_nonneg (v i)) hp₀.ne'] using hpow
  obtain ⟨z, hz⟩ := exists_minimizer_on_affine_gradient (pi_double_dual_surjective F hreflexive) gradient hpoincare a
    energy hcontinuous henergy hbdd
  refine ⟨z, fun w => ?_⟩
  simp only [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hz w) hp₀.le

/-- Strict convexity gives uniqueness on an affine gradient class when
the gradient is injective on the variations. -/
theorem eq_of_minimal_affine_gradient
    {Z F : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup F] [Module ℝ F]
    (gradient : Z →ₗ[ℝ] F) (hinj : Function.Injective gradient) (a : F)
    {energy : F → ℝ} (henergy : StrictConvexOn ℝ univ energy)
    {z w : Z} (hz : ∀ t : Z, energy (a + gradient z) ≤ energy (a + gradient t))
    (hw : ∀ t : Z, energy (a + gradient w) ≤ energy (a + gradient t)) :
    z = w := by
  let A : Z → F := fun t => a + gradient t
  have hA : Function.Injective A := fun _ _ h => hinj (add_left_cancel h)
  have hconv : Convex ℝ (range A) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ r s _ _ hrs
    refine ⟨r • x + s • y, ?_⟩
    simp only [A, map_add, map_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, hrs, one_smul]
  have hmin (v : Z) (hv : ∀ t : Z, energy (A v) ≤ energy (A t)) :
      IsMinOn energy (range A) (A v) := by
    rintro _ ⟨t, rfl⟩
    exact hv t
  exact hA ((henergy.subset (subset_univ _) hconv).eq_of_isMinOn
    (hmin z hz) (hmin w hw) (mem_range_self z) (mem_range_self w))

end PLaplaceGenus
