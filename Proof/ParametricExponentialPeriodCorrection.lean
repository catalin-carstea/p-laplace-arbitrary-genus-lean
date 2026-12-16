import Proof.ExponentialPeriodCorrection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section

open Set Function Filter
open scoped Topology

namespace PLaplaceGenus

variable {A V : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Exact period correction persists when both the initial weight and
the correction directions are approximated in their Banach norms. The
target periods can also vary near zero. -/
theorem exists_exponential_period_correction_parametric
    (P : A →L[ℝ] V) (a₀ : A) (F₀ : V →L[ℝ] A) (ha₀ : P a₀ = 0)
    (L : V ≃L[ℝ] V) (hL : ∀ v, P (a₀ * F₀ v) = L v) :
    ∀ᶠ z : (A × (V →L[ℝ] A)) × V in 𝓝 ((a₀,F₀),0),
      ∃ v : V, P (z.1.1 * NormedSpace.exp (z.1.2 v)) = z.2 := by
  let U := A × (V →L[ℝ] A)
  let X := U × V
  let fst := ContinuousLinearMap.fst ℝ U V
  let snd := ContinuousLinearMap.snd ℝ U V
  let firstA := (ContinuousLinearMap.fst ℝ A (V →L[ℝ] A)).comp fst
  let firstF := (ContinuousLinearMap.snd ℝ A (V →L[ℝ] A)).comp fst
  let x₀ : X := ((a₀,F₀),0)
  let D := P.comp (a₀ • F₀.comp snd + firstA)
  let T := fst.prod D
  let K (z : X) := (z.1, P (z.1.1 * NormedSpace.exp (z.1.2 z.2)))
  have hD (z : X) : D z = P z.1.1 + L z.2 := by
    change P (a₀ * F₀ z.2 + z.1.1) = _
    rw [map_add, hL, add_comm]
  have hT (z : X) : T z = (z.1, P z.1.1 + L z.2) := Prod.ext rfl (hD z)
  have hTinj : Injective T := by
    intro z w h
    rw [hT,hT] at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    rw [h1, add_right_inj] at h2
    exact Prod.ext h1 (L.injective h2)
  have hTsurj : Surjective T := by
    intro z
    refine ⟨(z.1,L.symm (z.2-P z.1.1)), ?_⟩
    rw [hT]
    simp
  let T' := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hTinj)
    (LinearMap.range_eq_top.mpr hTsurj)
  have hApply : HasStrictFDerivAt (fun z : X => z.1.2 z.2) (F₀.comp snd) x₀ := by
    have h := firstF.hasStrictFDerivAt (x := x₀) |>.clm_apply (snd.hasStrictFDerivAt (x := x₀))
    change HasStrictFDerivAt _ (F₀.comp snd + firstF.flip 0) x₀ at h
    have hFlip : firstF.flip 0 = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      change firstF z 0 = 0
      exact map_zero (firstF z)
    rwa [hFlip,add_zero] at h
  have hExp : HasStrictFDerivAt (fun z : X => NormedSpace.exp (z.1.2 z.2))
      (F₀.comp snd) x₀ := by
    have he : HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (F₀ 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    have h := he.comp x₀ hApply
    have hm : (1 : A →L[ℝ] A).comp (F₀.comp snd) = F₀.comp snd := by
      apply ContinuousLinearMap.ext
      intro z
      rfl
    rw [hm] at h
    exact h
  have hMul : HasStrictFDerivAt (fun z : X => z.1.1 * NormedSpace.exp (z.1.2 z.2))
      (a₀ • F₀.comp snd + firstA) x₀ := by
    have hm := firstA.hasStrictFDerivAt (x := x₀) |>.mul hExp
    have hcoef : firstA x₀ • F₀.comp snd + NormedSpace.exp (F₀ (0 : V)) • firstA =
        a₀ • F₀.comp snd + firstA := by
      rw [show firstA x₀ = a₀ from rfl, map_zero, NormedSpace.exp_zero, one_smul]
    rw [hcoef] at hm
    exact hm
  have hK : HasStrictFDerivAt K (T' : X →L[ℝ] X) x₀ :=
    fst.hasStrictFDerivAt.prodMk (P.hasStrictFDerivAt.comp _ hMul)
  have hK₀ : K x₀ = x₀ := by simp [K, x₀, ha₀]
  have hit := hK.eventually_right_inverse
  rw [hK₀] at hit
  filter_upwards [hit] with z hz
  obtain ⟨h1,h2⟩ := Prod.mk.inj hz
  refine ⟨(hK.localInverse K T' x₀ z).2, ?_⟩
  simp only [K] at h1 h2
  simpa only [h1] using h2

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_exponential_period_correction_parametric
