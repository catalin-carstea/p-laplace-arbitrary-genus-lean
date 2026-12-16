import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section

open Set Function Filter
open scoped Topology

namespace PLaplaceGenus

variable {A V : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Near a weight with zero periods, exponentiating a linear combination
of corrections solves the exact period equations whenever their first
periods form an invertible linear map. -/
theorem exists_exponential_period_correction
    (P : A →L[ℝ] V) (F : V →L[ℝ] A) (a₀ : A)
    (ha₀ : P a₀ = 0) (L : V ≃L[ℝ] V)
    (hL : ∀ v, P (a₀ * F v) = L v) :
    ∀ᶠ a in 𝓝 a₀, ∃ v : V, P (a * NormedSpace.exp (F v)) = 0 := by
  let fst := ContinuousLinearMap.fst ℝ A V
  let snd := ContinuousLinearMap.snd ℝ A V
  let D := P.comp (a₀ • (F.comp snd) + fst)
  let T := fst.prod D
  let K (z : A × V) := (z.1, P (z.1 * NormedSpace.exp (F z.2)))
  have hD (z : A × V) : D z = P z.1 + L z.2 := by
    change P (a₀ * F z.2 + z.1) = _
    rw [map_add, hL, add_comm]
  have hT (z : A × V) : T z = (z.1, P z.1 + L z.2) :=
    Prod.ext rfl (hD z)
  have hTinj : Injective T := by
    intro z w h
    rw [hT, hT] at h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    change P z.1 + L z.2 = P w.1 + L w.2 at hsnd
    rw [hfst, add_right_inj] at hsnd
    exact Prod.ext hfst (L.injective hsnd)
  have hTsurj : Surjective T := by
    intro z
    refine ⟨(z.1,L.symm (z.2-P z.1)), ?_⟩
    rw [hT]
    simp
  let T' := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hTinj)
    (LinearMap.range_eq_top.mpr hTsurj)
  have hExp : HasStrictFDerivAt (fun z : A × V => NormedSpace.exp (F z.2))
      (F.comp snd) (a₀, (0 : V)) := by
    let g := F.comp snd
    have hg₀ : g (a₀,(0 : V)) = 0 := F.map_zero
    have he : HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A)
        (g (a₀,(0 : V))) := by rw [hg₀]; exact hasStrictFDerivAt_exp_zero
    have h := he.comp (a₀,(0 : V)) g.hasStrictFDerivAt
    have hm : (1 : A →L[ℝ] A).comp g = g := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [hm] at h
    exact h
  have hMul : HasStrictFDerivAt (fun z : A × V => z.1 * NormedSpace.exp (F z.2))
      (a₀ • (F.comp snd) + fst) (a₀, (0 : V)) := by
    have hx : fst (a₀,(0 : V)) = a₀ := rfl
    have hm := fst.hasStrictFDerivAt.mul hExp
    have hcoef :
        fst (a₀,(0 : V)) • (F.comp snd) + NormedSpace.exp (F (0 : V)) • fst =
          a₀ • (F.comp snd) + fst := by
      rw [hx, map_zero, NormedSpace.exp_zero, one_smul]
    rw [hcoef] at hm
    exact hm
  have hK : HasStrictFDerivAt K (T' : (A × V) →L[ℝ] A × V) (a₀, (0 : V)) :=
    fst.hasStrictFDerivAt.prodMk (P.hasStrictFDerivAt.comp _ hMul)
  have hKa : K (a₀,0) = (a₀,0) := by
    simp [K, ha₀]
  have hit := hK.eventually_right_inverse
  rw [hKa] at hit
  have ht : Tendsto (fun a : A => (a,(0 : V))) (𝓝 a₀) (𝓝 (a₀,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [ht.eventually hit] with a hae
  obtain ⟨ha,hv⟩ := Prod.mk.inj hae
  refine ⟨(hK.localInverse K T' (a₀,0) (a,0)).2, ?_⟩
  simp only [K] at ha hv
  simpa only [ha] using hv

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_exponential_period_correction
