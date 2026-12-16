import Proof.FoundationSupplement.TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Function Set Metric TauCeti
open scoped NNReal Topology BoundedContinuousFunction

namespace PLaplaceGenus

/-- A positive Hölder function on a compact metric space has Hölder real powers.
Compactness gives both a uniform positive lower bound and a bounded derivative
of the scalar power on the full range. -/
theorem exists_holderSpace_rpow_of_pos
    {X : Type*} [MetricSpace X] [CompactSpace X] {α : ℝ≥0}
    (q : HolderSpace α X ℝ) (hq : ∀ x, 0 < q x) (p : ℝ) :
    ∃ Q : HolderSpace α X ℝ, ∀ x, Q x = q x ^ p := by
  have hcompact : IsCompact (univ : Set X) := isCompact_univ
  obtain ⟨m, hm, hmq⟩ := hcompact.exists_forall_le' q.continuous.continuousOn (fun x _ => hq x)
  let N := ‖q‖ + 1
  have hmem (x : X) : q x ∈ Icc m N := ⟨hmq x (mem_univ _),
    (le_abs_self _).trans ((q.norm_apply_le x).trans (le_add_of_nonneg_right zero_le_one))⟩
  let f (t : ℝ) := t ^ p
  let df (t : ℝ) := p * t ^ (p - 1)
  have hdf (t : ℝ) (ht : t ∈ Icc m N) : HasDerivAt f (df t) t :=
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm ht.1).ne')
  have hdc : ContinuousOn (fun t => |df t|) (Icc m N) := by
    apply ContinuousOn.abs
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
      Or.inl (lt_of_lt_of_le hm hx.1).ne')
  obtain ⟨K, hK⟩ := ((isCompact_Icc (a := m) (b := N)).image_of_continuousOn hdc).bddAbove
  let K₀ : ℝ≥0 := K.toNNReal
  have hK' (t : ℝ) (ht : t ∈ Icc m N) : |df t| ≤ K₀ := by
    exact (hK ⟨t, ht, rfl⟩).trans (Real.le_coe_toNNReal _)
  have hLip (s t : ℝ) (hs : s ∈ Icc m N) (ht : t ∈ Icc m N) :
      dist (f s) (f t) ≤ K₀ * dist s t := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hdf y hy).hasDerivWithinAt) hK' ht hs
  have hHolder : HolderWith (K₀ * ‖q‖₊) α (f ∘ q) := by
    rw [← holderOnWith_univ]
    apply HolderOnWith.of_dist_le
    intro x _ y _
    calc
      dist (f (q x)) (f (q y)) ≤ K₀ * dist (q x) (q y) := hLip _ _ (hmem _) (hmem _)
      _ ≤ K₀ * (‖q‖ * dist x y ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (q.holderWith_nnnorm.dist_le x y) K₀.coe_nonneg
      _ = _ := by push_cast; ring
  have hFc : Continuous (f ∘ q) :=
    continuous_iff_continuousAt.2 fun x =>
      (Real.continuousAt_rpow_const (q x) p (Or.inl (hq x).ne')).comp q.continuous.continuousAt
  have hBound : Bornology.IsBounded (range (f ∘ q)) :=
    (isCompact_range hFc).isBounded
  let Q : X →ᵇ ℝ := ⟨⟨f ∘ q, hFc⟩, isBounded_range_iff.mp hBound⟩
  exact ⟨HolderSpace.ofBoundedContinuousFunction Q hHolder.memHolder, fun _ => rfl⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderSpace_rpow_of_pos
