import Proof.FoundationSupplement.TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Metric TauCeti
open scoped NNReal BoundedContinuousFunction

namespace PLaplaceGenus

/-- A positive Hölder function admits every real pointwise power as a Hölder function. -/
theorem exists_holder_rpow_positive {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (f : HolderSpace α X ℝ) {m : ℝ} (hm : 0 < m) (hfm : ∀ x, m ≤ f x) (b : ℝ) :
    ∃ g : HolderSpace α X ℝ, ∀ x, g x = f x ^ b := by
  let M := max m ‖f‖
  let S : Set ℝ := Icc m M
  have hS : ∀ x, f x ∈ S := by
    intro x
    refine ⟨hfm x, ?_⟩
    exact (le_abs_self (f x)).trans ((f.norm_apply_le x).trans (le_max_right _ _))
  have hpos : ∀ x ∈ S, 0 < x := fun _ hx => hm.trans_le hx.1
  have hc : ContinuousOn (fun x : ℝ => x ^ b) S := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (x := x) (p := b) (Or.inl (ne_of_gt (hpos x hx)))).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (fun x : ℝ => ‖b * x ^ (b - 1)‖) S := by
    intro x hx
    exact (((Real.hasDerivAt_rpow_const (x := x) (p := b - 1)
      (Or.inl (ne_of_gt (hpos x hx)))).continuousAt.const_mul b).norm).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hdc
  let K : ℝ≥0 := (max C 0).toNNReal
  have hK : ∀ x ∈ S, ‖b * x ^ (b - 1)‖₊ ≤ K := by
    intro x hx
    apply NNReal.coe_le_coe.mp
    simpa [K] using (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hLip : LipschitzOnWith K (fun x : ℝ => x ^ b) S :=
    (convex_Icc m M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (Real.hasDerivAt_rpow_const (x := x) (p := b)
        (Or.inl (ne_of_gt (hpos x hx)))).hasDerivWithinAt) hK
  have hH := hLip.holderOnWith.comp_holderWith f.holderWith hS
  have hbound : ∃ D : ℝ, ∀ x, ‖f x ^ b‖ ≤ D := by
    obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hc.norm
    exact ⟨D, fun x => hD (mem_image_of_mem _ (hS x))⟩
  obtain ⟨D, hD⟩ := hbound
  let g : C(X, ℝ) := ⟨fun x => f x ^ b, hc.comp_continuous f.continuous hS⟩
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound g (2 * D) (by
    intro x y
    exact (dist_le_norm_add_norm _ _).trans (by simpa [g, two_mul] using add_le_add (hD x) (hD y)))
  refine ⟨HolderSpace.ofBoundedContinuousFunction gb ?_, fun _ => rfl⟩
  change MemHolder α (fun x => f x ^ b)
  simpa only [one_mul, Function.comp_def] using hH.memHolder

#print axioms exists_holder_rpow_positive
end PLaplaceGenus
