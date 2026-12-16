import ReducedEnergySqueeze
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace PLaplaceGenus

/-- A supporting bulk derivative at a minimizing lift gives the Fréchet
derivative of the reduced energy at that trace. The upper estimate compares
with the same lift translated by the bounded trace right inverse. -/
theorem hasFDerivAt_reducedEnergy_of_bulk_support
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tr : X →L[ℝ] Y} {R : Y →L[ℝ] X} (hR : ∀ y, tr (R y) = y)
    {E : X → ℝ} {u : Y → X} (hu : ∀ y, tr (u y) = y)
    (hmin : ∀ y x, tr x = y → E (u y) ≤ E x)
    {J : X →L[ℝ] ℝ} {f : Y} (hJ : HasFDerivAt E J (u f))
    (hSupport : ∀ x, J (x - u f) ≤ E x - E (u f))
    (hKernel : ∀ x, tr x = 0 → J x = 0) :
    HasFDerivAt (fun y => E (u y)) (J.comp R) f := by
  let v (y : Y) : X := u f + R (y - f)
  have hsub : HasFDerivAt (fun y => y - f) (ContinuousLinearMap.id ℝ Y) f :=
    (hasFDerivAt_id f).sub_const f
  have hv : HasFDerivAt v R f := by
    simpa only [v, Function.comp_apply, ContinuousLinearMap.comp_id] using
      ((R.hasFDerivAt (x := f - f)).comp f (f := fun y => y - f) hsub).const_add (u f)
  have hvf : v f = u f := by simp [v]
  have huv : HasFDerivAt (E ∘ v) (J.comp R) f := (hvf ▸ hJ).comp f hv
  refine HasFDerivAt.of_isLittleO (IsLittleO.of_bound fun ε hε => ?_)
  have hub := huv.isLittleO.bound (c := ε) hε
  filter_upwards [hub] with y hy
  have htr (y : Y) : tr (v y) = y := by
    change tr (u f + R (y - f)) = y
    rw [map_add, hu, hR, add_comm f, sub_add_cancel]
  have hhi := hmin y (v y) (htr y)
  have hdiff : tr (u y - u f - R (y - f)) = 0 := by simp [hu, hR]
  have hJdiff := hKernel _ hdiff
  rw [map_sub, sub_eq_zero] at hJdiff
  have hlo : J (R (y - f)) ≤ E (u y) - E (u f) := hJdiff ▸ hSupport (u y)
  simp only [Function.comp_apply, hvf, ContinuousLinearMap.comp_apply, Real.norm_eq_abs] at hy ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (sub_le_sub_right (sub_le_sub_right hhi _) _).trans
    ((le_abs_self _).trans hy)

/-- The reduced energy over affine trace fibers inherits convexity from the
bulk energy. -/
theorem convexOn_reducedEnergy_of_minimizers
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {tr : X →ₗ[ℝ] Y} {E : X → ℝ} {u : Y → X}
    (hE : ConvexOn ℝ univ E) (hu : ∀ y, tr (u y) = y)
    (hmin : ∀ y x, tr x = y → E (u y) ≤ E x) : ConvexOn ℝ univ (E ∘ u) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  have htr : tr (a • u y + b • u z) = a • y + b • z := by simp [hu]
  exact (hmin _ _ htr).trans (hE.2 (mem_univ _) (mem_univ _) ha hb hab)

/-- Integrating the scalar derivative recovers the increment of a convex
differentiable energy, with interval integrability following from monotonicity. -/
theorem integral_eq_sub_of_convex_hasDerivAt {E J : ℝ → ℝ}
    (hE : ConvexOn ℝ univ E) (hJ : ∀ t, HasDerivAt E (J t) t) (a b : ℝ) :
    (∫ t in a..b, J t) = E b - E a := by
  have hdiff (t : ℝ) : DifferentiableAt ℝ E t := (hJ t).differentiableAt
  have hderiv : deriv E = J := funext fun t => (hJ t).deriv
  have hmono : Monotone (deriv E) := by
    rw [← monotoneOn_univ]
    exact hE.monotoneOn_deriv fun t _ => hdiff t
  rw [← hderiv]
  exact intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff t) hmono.intervalIntegrable

/-- Integrating the reduced boundary current on the straight trace segment
from zero reconstructs the energy up to its value at zero. -/
theorem integral_radial_derivative_eq_sub
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Y → ℝ} {J : Y → Y →L[ℝ] ℝ}
    (hE : ConvexOn ℝ univ E) (hJ : ∀ y, HasFDerivAt E (J y) y) (f : Y) :
    (∫ t in (0 : ℝ)..1, J (t • f) f) = E f - E 0 := by
  let L : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight f
  have hconv : ConvexOn ℝ univ (fun t : ℝ => E (t • f)) := by
    simpa [L, Function.comp_def] using hE.comp_linearMap L.toLinearMap
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ => E (t • f)) (J (t • f) f) t := by
    have ht : HasDerivAt (fun t : ℝ => t • f) f t := by
      simpa using (hasDerivAt_id t).smul_const f
    exact (hJ (t • f)).comp_hasDerivAt t ht
  simpa only [one_smul, zero_smul] using integral_eq_sub_of_convex_hasDerivAt hconv hderiv 0 1

/-- On an affine trace fiber, the bulk derivative at a minimizer vanishes on
directions with zero trace. -/
theorem traceKernel_current_zero_of_minimum
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    {tr : X →ₗ[ℝ] Y} {E : X → ℝ} {J : X →L[ℝ] ℝ} {u : X}
    (hD : HasFDerivAt E J u) (hmin : ∀ y, tr y = tr u → E u ≤ E y)
    (w : X) (hw : tr w = 0) : J w = 0 := by
  let affine (t : ℝ) := u + t • w
  let F := E ∘ affine
  have hline : HasDerivAt affine w 0 := by
    simpa [affine] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  have hbase : affine 0 = u := by simp [affine]
  have hd : HasDerivAt F (J w) 0 := (hbase ▸ hD).comp_hasDerivAt 0 hline
  have hmin' : IsMinOn F univ 0 := by
    intro t _
    change E (affine 0) ≤ E (affine t)
    rw [hbase]
    exact hmin (affine t) (by simp [affine, hw])
  exact (hmin'.isLocalMin (by simp)).hasDerivAt_eq_zero hd

/-- A collection of supporting linear functionals makes the energy convex. -/
theorem convexOn_of_global_linear_support
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : X → ℝ} {J : X → X →L[ℝ] ℝ}
    (hJ : ∀ u v, J u (v - u) ≤ E v - E u) : ConvexOn ℝ univ E := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hz : a * J z (x - z) + b * J z (y - z) = 0 := by
    have he : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      exact sub_self z
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using congrArg (J z) he
  change E z ≤ a * E x + b * E y
  nlinarith [mul_le_mul_of_nonneg_left (hJ z x) ha,
    mul_le_mul_of_nonneg_left (hJ z y) hb, congrArg (· * E z) hab]

/-- A family of minimizing lifts and supporting bulk derivatives gives a
boundary current and reconstructs the reduced energy by its radial integral. -/
theorem exists_boundaryCurrent_and_integral_of_bulk_support
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tr : X →L[ℝ] Y} {R : Y →L[ℝ] X} (hR : ∀ y, tr (R y) = y)
    {E : X → ℝ} {u : Y → X} (hu : ∀ y, tr (u y) = y)
    (hmin : ∀ y x, tr x = y → E (u y) ≤ E x)
    {J : X → X →L[ℝ] ℝ} (hD : ∀ u, HasFDerivAt E (J u) u)
    (hSupport : ∀ u v, J u (v - u) ≤ E v - E u)
    (hnonneg : ∀ u, 0 ≤ E u) (hzero : E 0 = 0) :
    let reduced (f : Y) := sInf (E '' {v | tr v = f})
    ∃ Λ : Y → Y →L[ℝ] ℝ,
      (∀ f w, Λ f (tr w) = J (u f) w) ∧
      (∀ f, HasFDerivAt reduced (Λ f) f) ∧
      ∀ f, reduced f = ∫ t in (0 : ℝ)..1, Λ (t • f) f := by
  intro reduced
  let Λ (f : Y) := (J (u f)).comp R
  have hkernel (f : Y) (w : X) (hw : tr w = 0) : J (u f) w = 0 :=
    traceKernel_current_zero_of_minimum (tr := tr.toLinearMap) (hD (u f))
      (fun v hv => hmin f v (hv.trans (hu f))) w hw
  have hpair (f : Y) (w : X) : Λ f (tr w) = J (u f) w := by
    have hk : tr (R (tr w) - w) = 0 := by rw [map_sub, hR, sub_self]
    have hw := hkernel f _ hk
    rw [map_sub, sub_eq_zero] at hw
    exact hw
  have hrep : reduced = E ∘ u := by
    funext f
    change sInf (E '' {v | tr v = f}) = E (u f)
    exact IsLeast.csInf_eq ⟨⟨u f, hu f, rfl⟩, by
      rintro x ⟨v, hv, rfl⟩
      exact hmin f v hv⟩
  have hder (f : Y) : HasFDerivAt reduced (Λ f) f := by
    rw [hrep]
    exact hasFDerivAt_reducedEnergy_of_bulk_support hR hu hmin (hD (u f))
      (hSupport (u f)) (hkernel f)
  have hconv : ConvexOn ℝ univ reduced := by
    rw [hrep]
    exact convexOn_reducedEnergy_of_minimizers (tr := tr.toLinearMap)
      (convexOn_of_global_linear_support hSupport) hu hmin
  have hred₀ : reduced 0 = 0 := by
    rw [hrep]
    exact le_antisymm ((hmin 0 0 (map_zero _)).trans_eq hzero) (hnonneg (u 0))
  refine ⟨Λ, hpair, hder, fun f => ?_⟩
  simpa only [hred₀, sub_zero] using (integral_radial_derivative_eq_sub hconv hder f).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_reducedEnergy_of_bulk_support
#print axioms PLaplaceGenus.convexOn_reducedEnergy_of_minimizers
#print axioms PLaplaceGenus.integral_eq_sub_of_convex_hasDerivAt

#print axioms PLaplaceGenus.integral_radial_derivative_eq_sub

#print axioms PLaplaceGenus.traceKernel_current_zero_of_minimum
#print axioms PLaplaceGenus.convexOn_of_global_linear_support

#print axioms PLaplaceGenus.exists_boundaryCurrent_and_integral_of_bulk_support
