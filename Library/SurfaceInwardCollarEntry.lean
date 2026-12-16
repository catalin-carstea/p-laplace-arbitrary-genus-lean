import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Forward trajectories of an inward field enter the open half-plane

A real function with `g 0 ≥ 0` whose derivative is positive wherever it vanishes is strictly
positive at every positive time. Applied to the normal coordinate of a curve in the model
half-plane, this says that the forward trajectory of a field that points strictly inward along
the boundary line enters the open half-plane immediately and never returns to its boundary.
-/

open Set Filter Topology

namespace PLaplaceGenus.SurfaceInwardCollar

/-- **Scalar barrier.** If `g 0 ≥ 0` and `g' t > 0` whenever `g t = 0` on `[0, T]`, then `g > 0`
on `(0, T]`. -/
theorem pos_of_deriv_pos_at_zero {g g' : ℝ → ℝ} {T : ℝ}
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t) (h0 : 0 ≤ g 0)
    (hbarrier : ∀ t ∈ Icc 0 T, g t = 0 → 0 < g' t) : ∀ t ∈ Ioc 0 T, 0 < g t := by
  have hcont : ContinuousOn g (Icc 0 T) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  -- first, `g ≥ 0` on `[0, T]` by the fencing theorem applied to `-g ≤ 0`
  have hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ g t := by
    intro t ht
    have := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -g t) (f' := fun t => -g' t)
      (a := 0) (b := T) hcont.neg
      (fun x hx => (hderiv x (Ico_subset_Icc_self hx)).neg.hasDerivWithinAt)
      (B := fun _ => 0) (B' := fun _ => 0) (by simpa using h0) (fun x => hasDerivAt_const x 0)
      (fun x hx hgx => by
        have : g x = 0 := by simpa using hgx
        simpa using hbarrier x (Ico_subset_Icc_self hx) this) ht
    simpa using this
  -- a positive-time zero would be a one-sided local minimum with positive derivative
  intro s hs
  refine lt_of_le_of_ne (hnonneg s (Ioc_subset_Icc_self hs)) fun hzero => ?_
  have hsT : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
  have hmin : IsLocalMinOn g (Icc 0 s) s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← hzero]
    exact hnonneg u ⟨hu.1, hu.2.trans hs.2⟩
  have hd : HasFDerivWithinAt g ((1 : ℝ →L[ℝ] ℝ).smulRight (g' s)) (Icc 0 s) s :=
    (hderiv s hsT).hasDerivWithinAt.hasFDerivWithinAt
  have hseg : segment ℝ s (s + -s) ⊆ Icc 0 s := by
    rw [add_neg_cancel, segment_symm, segment_eq_Icc hs.1.le]
  have := hmin.hasFDerivWithinAt_nonneg hd (mem_posTangentConeAt_of_segment_subset hseg)
  have hpos := hbarrier s hsT hzero.symm
  simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    smul_eq_mul] at this
  nlinarith [hs.1]

/-- **Forward entry into the open half-plane.** Let `γ` be a curve in the plane with
`γ' t = W (γ t)` on `[0, T]`, starting in the closed half-plane `{q | 0 ≤ q 0}`. If `W` points
strictly inward at every point of the boundary line `{q | q 0 = 0}` visited by `γ`, then `γ t`
lies in the open half-plane for all `t ∈ (0, T]`. -/
theorem halfPlane_forward_entry {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (W (γ t)) t) (h0 : 0 ≤ γ 0 0)
    (hW : ∀ t ∈ Icc 0 T, γ t 0 = 0 → 0 < W (γ t) 0) :
    ∀ t ∈ Ioc 0 T, 0 < γ t 0 := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  refine pos_of_deriv_pos_at_zero (g := fun t => γ t 0) (g' := fun t => W (γ t) 0)
    (fun t ht => ?_) h0 hW
  exact ℓ.hasFDerivAt.comp_hasDerivAt t (hγ t ht)

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.pos_of_deriv_pos_at_zero
#print axioms PLaplaceGenus.SurfaceInwardCollar.halfPlane_forward_entry
