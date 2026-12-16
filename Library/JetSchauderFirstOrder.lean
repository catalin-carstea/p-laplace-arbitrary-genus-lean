import EllipticCoefficientFreeze
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

set_option maxHeartbeats 1700000

open Function Set Metric
open scoped NNReal Topology

namespace PLaplaceGenus

/-- A derivative bound on a convex set controls every smaller Hölder exponent
of the value field by the corresponding diameter power. -/
theorem holderOnWith_of_withinDerivative_bound_on_convex
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} (hs : Convex ℝ s) {α D M : ℝ≥0} (hα : α ≤ 1)
    {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hM : ∀ x ∈ s, ‖f' x‖ ≤ M) :
    HolderOnWith (M * D ^ (1 - (α : ℝ))) α f s := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hLip : dist (f x) (f y) ≤ M * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hM hy hx
  by_cases hxy : x = y
  · subst y
    have hp : 0 ≤ dist x x ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rw [dist_self]
    positivity
  have hpos := dist_pos.mpr hxy
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have hexp : (α : ℝ) + (1 - (α : ℝ)) = 1 := by ring
  calc
    dist (f x) (f y) ≤ M * dist x y := hLip
    _ = M * (dist x y ^ (α : ℝ) * dist x y ^ (1 - (α : ℝ))) := by
      rw [← Real.rpow_add hpos, hexp, Real.rpow_one]
    _ ≤ M * (dist x y ^ (α : ℝ) * (D : ℝ) ^ (1 - (α : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hpos.le (hdiam x hx y hy) (sub_nonneg.mpr hα'))
        (Real.rpow_nonneg hpos.le _)) M.coe_nonneg
    _ = ↑(M * D ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := by push_cast; ring

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

/-- The first-order drift term contributes only the suprema of the gradient
and Hessian to the Hölder right-hand side. -/
theorem jetFirstOrder_bounds_on_convex
    {s : Set E} (hs : Convex ℝ s) {α R MB KB MD MH : ℝ≥0} (hα : α ≤ 1)
    {b : E → E} {d : E → G} {h : E → H}
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ R)
    (hb : HolderOnWith KB α b s) (hMB : ∀ x ∈ s, ‖b x‖ ≤ MB)
    (hd : ∀ x ∈ s, HasFDerivWithinAt d (h x) s x)
    (hMD : ∀ x ∈ s, ‖d x‖ ≤ MD) (hMH : ∀ x ∈ s, ‖h x‖ ≤ MH) :
    (∀ x ∈ s, |d x (b x)| ≤ MD * MB) ∧
      HolderOnWith (MH * R ^ (1 - (α : ℝ)) * MB + MD * KB) α (fun x => d x (b x)) s := by
  have hD := holderOnWith_of_withinDerivative_bound_on_convex hs hα hdiam hd hMH
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ((d x).le_opNorm (b x)).trans
      (mul_le_mul (hMD x hx) (hMB x hx) (norm_nonneg _) MD.coe_nonneg)
  · apply HolderOnWith.of_dist_le
    intro x hx y hy
    have he : d x (b x) - d y (b y) = (d x - d y) (b x) + d y (b x - b y) := by
      rw [sub_apply, map_sub]
      ring
    have hDxy : ‖d x - d y‖ ≤ ↑(MH * R ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) := by
      have h := hD.dist_le hx hy
      rwa [@dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup] at h
    have hbxy : ‖b x - b y‖ ≤ KB * dist x y ^ (α : ℝ) := by
      simpa only [dist_eq_norm] using hb.dist_le hx hy
    rw [Real.dist_eq, he]
    calc
      _ ≤ |(d x - d y) (b x)| + |d y (b x - b y)| := abs_add_le _ _
      _ ≤ ‖d x - d y‖ * ‖b x‖ + ‖d y‖ * ‖b x - b y‖ :=
        add_le_add ((d x - d y).le_opNorm _) ((d y).le_opNorm _)
      _ ≤ ↑(MH * R ^ (1 - (α : ℝ))) * dist x y ^ (α : ℝ) * MB +
          MD * (KB * dist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hDxy (hMB x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hMD y hy) hbxy (norm_nonneg _) MD.coe_nonneg)
      _ = _ := by push_cast; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.jetFirstOrder_bounds_on_convex
