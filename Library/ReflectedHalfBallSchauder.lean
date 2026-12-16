import FlatBoundaryGlue
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric Matrix InnerProductSpace Laplacian TauCeti TauCeti.PDE
open scoped NNReal ContDiff Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Reflection across the line whose (k)-th Euclidean coordinate vanishes. -/
def flatReflection (k : Fin 2) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

@[simp] theorem flatReflection_coord (k i : Fin 2) (x : E) :
    flatReflection k x i = if i = k then -x i else x i := by
  rw [flatReflection, LinearIsometryEquiv.piLpCongrRight_apply]
  split <;> simp_all

@[simp] theorem flatReflection_same (k : Fin 2) (x : E) :
    flatReflection k x k = -x k := by simp

@[simp] theorem flatReflection_self_self (k : Fin 2) (x : E) :
    flatReflection k (flatReflection k x) = x := by
  ext i
  by_cases hi : i = k <;> simp [flatReflection_coord, hi]

@[simp] theorem flatReflection_apply_of_zero (k : Fin 2) {x : E} (hx : x k = 0) :
    flatReflection k x = x := by
  ext i
  by_cases hi : i = k
  · subst i
    simp [hx]
  · simp [flatReflection_coord, hi]

/-- Odd extension of a function on the positive half-space. -/
def flatOddExtension (k : Fin 2) (u : E → ℝ) (x : E) : ℝ :=
  if 0 ≤ x k then u x else -u (flatReflection k x)

private theorem flatReflection_mem_ball (k : Fin 2) {x : E} {r : ℝ} (hx : x ∈ ball 0 r) :
    flatReflection k x ∈ ball 0 r := by
  simpa only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hx

private theorem laplacian_flatOddExtension_reflection (k : Fin 2) {u : E → ℝ} {r : ℝ}
    (hzero : ∀ x ∈ ball (0 : E) r, x k = 0 → u x = 0)
    {x : E} (hx : x ∈ ball (0 : E) r) :
    Δ (flatOddExtension k u) (flatReflection k x) = -Δ (flatOddExtension k u) x := by
  have he : (flatOddExtension k u) ∘ flatReflection k =ᶠ[𝓝 x] -flatOddExtension k u := by
    filter_upwards [isOpen_ball.eventually_mem hx] with y hy
    rcases lt_trichotomy (y k) 0 with hneg | hzero' | hpos
    · simp [flatOddExtension, hneg.le, hneg.not_ge]
    · simp [flatOddExtension, hzero', hzero y hy hzero']
    · have hn : ¬0 ≤ -(y k) := by simpa using hpos
      simp [flatOddExtension, hpos.le, hn]
  have h := (laplacian_congr_nhds he).eq_of_nhds
  simpa only [laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    laplacian_neg, Pi.neg_apply] using h

/-- The full-ball Schauder estimate gives a flat boundary estimate for an
odd reflection whenever the reflected function has the indicated
qualitative second-jet regularity. The right-hand side is supplied only
on the positive part of the ball. -/
theorem exists_holderOnWith_hessian_flatHalfBall_of_oddReflection
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : Fin 2) {r : ℝ} {Mu K : ℝ≥0} {u f : E → ℝ}, 0 < r →
        (∀ x ∈ ball (0 : E) (2 * r), x k = 0 → u x = 0) →
        (∀ x ∈ ball (0 : E) (2 * r), 0 ≤ x k → |u x| ≤ Mu) →
        ContDiffOn ℝ 2 (flatOddExtension k u) (ball 0 (2 * r)) →
        (∀ ρ < 2 * r, ∃ V : ℝ≥0,
          HolderOnWith V α (iteratedFDeriv ℝ 2 (flatOddExtension k u)) (closedBall 0 ρ)) →
        HolderOnWith K α f (ball (0 : E) (2 * r) ∩ {x : E | 0 ≤ x k}) →
        (∀ x ∈ ball (0 : E) (2 * r), 0 ≤ x k → Δ (flatOddExtension k u) x = f x) →
        HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + 2 * K)).toNNReal α
          (iteratedFDeriv ℝ 2 (flatOddExtension k u))
          (closedBall 0 r ∩ {x : E | 0 ≤ x k}) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := 1) hα hα1 1 1 0
  refine ⟨C, hC, fun k {r Mu K u f} hr hz hu hD hV hF hEq => ?_⟩
  let U := ball (0 : E) (2 * r)
  let v := flatOddExtension k u
  let ℓ : E →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  have hp : HolderOnWith K α (Δ v) (flatPositive ℓ U) := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hx' : x ∈ U ∧ 0 ≤ x k := hx
    have hy' : y ∈ U ∧ 0 ≤ y k := hy
    rw [hEq x hx'.1 hx'.2, hEq y hy'.1 hy'.2]
    exact hF.dist_le hx' hy'
  have hm : HolderOnWith K α (Δ v) (flatNegative ℓ U) := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have hx' : x ∈ U ∧ x k ≤ 0 := hx
    have hy' : y ∈ U ∧ y k ≤ 0 := hy
    have hxR : flatReflection k x ∈ U := flatReflection_mem_ball k hx'.1
    have hyR : flatReflection k y ∈ U := flatReflection_mem_ball k hy'.1
    have hxR' : 0 ≤ flatReflection k x k := by simpa using hx'.2
    have hyR' : 0 ≤ flatReflection k y k := by simpa using hy'.2
    have hex : Δ v x = -f (flatReflection k x) := by
      rw [← hEq _ hxR hxR', laplacian_flatOddExtension_reflection k hz hx'.1, neg_neg]
    have hey : Δ v y = -f (flatReflection k y) := by
      rw [← hEq _ hyR hyR', laplacian_flatOddExtension_reflection k hz hy'.1, neg_neg]
    rw [hex, hey, dist_neg_neg]
    simpa only [LinearIsometryEquiv.dist_map] using hF.dist_le ⟨hxR, hxR'⟩ ⟨hyR, hyR'⟩
  have hΔ := holderOnWith_of_flatSplit ℓ (convex_ball (0 : E) (2 * r)) hp hm
  have hbound : ∀ x ∈ U, |v x| ≤ Mu := by
    intro x hx
    by_cases h : 0 ≤ x k
    · simpa only [v, flatOddExtension, ite_eq_left h] using hu x hx h
    · have hR : 0 ≤ flatReflection k x k := by simpa using (lt_of_not_ge h).le
      simpa only [v, flatOddExtension, ite_eq_right h, abs_neg] using
        hu (flatReflection k x) (flatReflection_mem_ball k hx) hR
  have hId {x : E} : (∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j •
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = Δ v x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp [Matrix.one_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  have hL : HolderOnWith (2 * K) α (fun x => ∑ i : Fin 2, ∑ j : Fin 2,
        (1 : Matrix (Fin 2) (Fin 2) ℝ) i j •
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) U := by
    rw [two_mul]
    simpa only [hId] using hΔ
  have hCext := hest (Ka := 0) hr (uniformlyEllipticOn_const_one_one U)
    (fun i j => HolderOnWith.of_dist_le fun _ _ _ _ => by simp)
    (by simp) hD hbound hV hL
  exact hCext.mono inter_subset_left

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_hessian_flatHalfBall_of_oddReflection
