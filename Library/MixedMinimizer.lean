import TauAdapterDirectMethod
import NormPowerConvexity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Bornology NormedSpace Set
open scoped NNReal

namespace PLaplaceGenus

/-- A coercive power term gives the bounded sublevel needed to minimize a continuous
convex energy on the space of variations. -/
theorem exists_minimizer_of_norm_rpow_lower_bound {Z E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (href : Function.Surjective (inclusionInDoubleDual ℝ Z))
    (A : Z →L[ℝ] E) (a : E) {C : ℝ≥0} (hA : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖A z‖)
    {r : ℝ} (hr : 0 < r) (energy : Z → ℝ) (hc : Continuous energy)
    (hconv : ConvexOn ℝ univ energy)
    (hlower : ∀ z, ‖a + A z‖ ^ r / r ≤ energy z) :
    ∃ z : Z, ∀ w : Z, energy z ≤ energy w := by
  let R : ℝ := (r * energy 0) ^ r⁻¹
  have hbound : IsBounded ((univ : Set Z) ∩ {z | energy z ≤ energy 0}) := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 ((C : ℝ) * (R + ‖a‖))) ?_
    rintro z ⟨_, hz⟩
    have hpow : ‖a + A z‖ ^ r ≤ r * energy 0 := by
      simpa only [mul_comm r] using (div_le_iff₀ hr).mp ((hlower z).trans hz)
    have ha : ‖a + A z‖ ≤ R := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg (a + A z)) r) hpow
        (inv_nonneg.mpr hr.le)
      simpa only [R, Real.rpow_rpow_inv (norm_nonneg (a + A z)) hr.ne'] using h
    have hAz : ‖A z‖ ≤ R + ‖a‖ := by
      calc
        ‖A z‖ = ‖(a + A z) - a‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖a + A z‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ R + ‖a‖ := add_le_add_left ha _
    have hzbound := (hA z).trans (mul_le_mul_of_nonneg_left hAz C.coe_nonneg)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzbound
  obtain ⟨z, _, hz⟩ := exists_isMinOn_of_reflexive href isClosed_univ convex_univ
    (mem_univ (0 : Z)) energy hc hconv hbound
  exact ⟨z, fun w => hz (mem_univ w)⟩

private theorem convexOn_norm_rpow_of_ge_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ (univ : Set E) (fun x => ‖x‖ ^ r) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hnorm := (convexOn_norm (convex_univ : Convex ℝ (univ : Set E))).2 hx hy ha hb hab
  exact (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)).trans
    ((convexOn_rpow hr).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)

private theorem convexOn_affine_norm_rpow {Z E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Z →L[ℝ] E) (a : E) {r : ℝ} (hr : 1 ≤ r) :
    ConvexOn ℝ (univ : Set Z) (fun z => ‖a + A z‖ ^ r / r) := by
  let L : Z →ᵃ[ℝ] E := A.toLinearMap.toAffineMap + AffineMap.const ℝ Z a
  have hr' : 0 < r := by linarith
  have h := (convexOn_norm_rpow_of_ge_one (E := E) hr).comp_affineMap L
  simpa only [preimage_univ, Function.comp_apply, L, AffineMap.coe_add, LinearMap.coe_toAffineMap, Pi.add_apply,
    AffineMap.const_apply, ContinuousLinearMap.coe_coe, add_comm a, smul_eq_mul, div_eq_inv_mul]
    using h.smul (inv_nonneg.mpr hr'.le)

/-- The sum of two normalized norm powers attains its minimum for every affine
offset when the leading gradient obeys a Poincaré estimate. -/
theorem exists_minimizer_mixed_gradient {Z E F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (href : Function.Surjective (inclusionInDoubleDual ℝ Z))
    (A : Z →L[ℝ] E) (B : Z →L[ℝ] F) (a : E) (b : F)
    {C : ℝ≥0} (hA : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖A z‖)
    {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    let energy (z : Z) := ‖a + A z‖ ^ r / r + ‖b + B z‖ ^ s / s
    ∃ z : Z, ∀ w : Z, energy z ≤ energy w := by
  intro energy
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := by linarith
  refine exists_minimizer_of_norm_rpow_lower_bound href A a hA hr' energy ?_ ?_ ?_
  · exact (((Real.continuous_rpow_const hr'.le).comp
      (continuous_const.add A.continuous).norm).div_const _).add
      (((Real.continuous_rpow_const hs'.le).comp
        (continuous_const.add B.continuous).norm).div_const _)
  · exact (convexOn_affine_norm_rpow A a hr).add (convexOn_affine_norm_rpow B b hs)
  · intro z
    exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs'.le)

private theorem strictConvexOn_affine_norm_rpow {Z E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (A : Z →L[ℝ] E) (a : E) (hinj : Function.Injective A)
    {r : ℝ} (hr : 1 < r) :
    StrictConvexOn ℝ univ (fun z => ‖a + A z‖ ^ r / r) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy c d hc hd hcd
  have hne : a + A x ≠ a + A y :=
    fun h => hxy (hinj (add_left_cancel h))
  have h := (strictConvexOn_norm_rpow hr).2 (mem_univ _) (mem_univ _) hne hc hd hcd
  have hA : a + A (c • x + d • y) = c • (a + A x) + d • (a + A y) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm,
      ← add_smul, hcd, one_smul]
  rw [← hA] at h
  simpa only [smul_eq_mul, add_div, mul_div_assoc] using
    div_lt_div_of_pos_right h (zero_lt_one.trans hr)

/-- Strict convexity of the coercive gradient norm gives a unique minimizer for
the normalized mixed energy. The other gradient requires only convexity. -/
theorem existsUnique_minimizer_mixed_gradient {Z E F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (href : Function.Surjective (inclusionInDoubleDual ℝ Z))
    (A : Z →L[ℝ] E) (B : Z →L[ℝ] F) (a : E) (b : F)
    {C : ℝ≥0} (hA : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖A z‖)
    {r s : ℝ} (hr : 1 < r) (hs : 1 ≤ s) :
    let energy (z : Z) := ‖a + A z‖ ^ r / r + ‖b + B z‖ ^ s / s
    ∃! z : Z, ∀ w : Z, energy z ≤ energy w := by
  intro energy
  obtain ⟨z, hz⟩ := exists_minimizer_mixed_gradient href A B a b hA hr.le hs
  have hinj := (A.antilipschitz_of_bound hA).injective
  have hstrict : StrictConvexOn ℝ univ energy :=
    (strictConvexOn_affine_norm_rpow A a hinj hr).add_convexOn
      (convexOn_affine_norm_rpow B b hs)
  refine ⟨z, hz, fun y hy => ?_⟩
  exact hstrict.eq_of_isMinOn (fun w _ => hy w) (fun w _ => hz w) (mem_univ y) (mem_univ z)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_minimizer_of_norm_rpow_lower_bound
#print axioms PLaplaceGenus.exists_minimizer_mixed_gradient

#print axioms PLaplaceGenus.existsUnique_minimizer_mixed_gradient
