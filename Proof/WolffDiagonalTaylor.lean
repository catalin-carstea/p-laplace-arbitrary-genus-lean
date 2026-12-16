import Proof.WolffJointTaylorExpansion
import Proof.WolffTaylorCorrection

open Set Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

private theorem Continuous.eventuallyEq_of_punctured_zero {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f =ᶠ[𝓝[≠] (0 : ℝ)] g) :
    f =ᶠ[𝓝 (0 : ℝ)] g := by
  have hf' : ContinuousWithinAt f ({0}ᶜ : Set ℝ) 0 := hf.continuousAt.continuousWithinAt
  have hg' : ContinuousWithinAt g ({0}ᶜ : Set ℝ) 0 := hg.continuousAt.continuousWithinAt
  have he : f 0 = g 0 := tendsto_nhds_unique hf' (hg'.congr' h.symm)
  filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
  by_cases hzero : t = 0
  · simpa only [hzero] using he
  · exact ht (by simpa using hzero)

/-- A perturbation divisible by an auxiliary power contributes one order
later on the diagonal if the residuals have the same constant coefficient.
Its new leading coefficient is the change in their first wavelength
coefficient after dividing by the auxiliary power. -/
theorem exists_diagonal_difference_factor
    (F G U : ℝ × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    {j : ℕ} (_hj : 0 < j) (A : ℝ)
    (heq : ∀ t h, F (t,h) - G (t,h) = t^j * U (t,h))
    (hzero : ∀ᶠ t : ℝ in 𝓝 0, F (t,0) = G (t,0))
    (hfirst : ∀ᶠ t : ℝ in 𝓝 0,
      deriv (fun h => F (t,h)) 0 - deriv (fun h => G (t,h)) 0 = t^j * A) :
    ∃ W : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧
      ∀ᶠ h : ℝ in 𝓝 0, F (h,h) - G (h,h) = h^(j+1) * A + h^(j+2) * W h := by
  let V (z : ℝ × ℝ) := U (z.2,z.1)
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := hU.comp (contDiff_snd.prodMk contDiff_fst)
  have hz : (fun t => V (0,t)) =ᶠ[𝓝[≠] (0 : ℝ)] 0 := by
    filter_upwards [hzero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hz
    have ht' : t ≠ 0 := by simpa using hz
    have he := heq t 0
    rw [ht, sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero j ht')
  let P (t : ℝ) := deriv (fun h => V (h,t)) 0
  have hP : Continuous P := by
    have he := contDiff_joint_wavelength_deriv V hV 1
    have hpair : Continuous (fun t : ℝ => ((0 : ℝ),t)) := continuous_const.prodMk continuous_id
    have hcomp := he.continuous.comp hpair
    have heq : P = (fun z : ℝ × ℝ => iteratedDeriv 1 (fun t => V (t,z.2)) z.1) ∘
        (fun t : ℝ => ((0 : ℝ),t)) := by
      funext t
      change deriv (fun h => V (h,t)) 0 = iteratedDeriv 1 (fun h => V (h,t)) 0
      rw [iteratedDeriv_one]
    rw [heq]
    exact hcomp
  have hP' : P =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => A := by
    filter_upwards [hfirst.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htn
    have ht' : t ≠ 0 := by simpa using htn
    have hDiff : (fun h => F (t,h)) - (fun h => G (t,h)) =
        fun h => t^j * V (h,t) := funext fun h => heq t h
    have hpair₁ : ContDiff ℝ (⊤ : ℕ∞) (fun h : ℝ => (t,h)) := contDiff_const.prodMk contDiff_id
    have hpair₂ : ContDiff ℝ (⊤ : ℕ∞) (fun h : ℝ => (h,t)) := contDiff_id.prodMk contDiff_const
    have hf : DifferentiableAt ℝ (fun h => F (t,h)) 0 :=
      (hF.comp hpair₁).differentiable (by simp) 0
    have hg : DifferentiableAt ℝ (fun h => G (t,h)) 0 :=
      (hG.comp hpair₁).differentiable (by simp) 0
    have hV₀ : DifferentiableAt ℝ (fun h => V (h,t)) 0 :=
      (hV.comp hpair₂).differentiable (by simp) 0
    have he := congrArg (fun f : ℝ → ℝ => deriv f 0) hDiff
    rw [deriv_sub hf hg, deriv_const_mul _ hV₀] at he
    exact mul_left_cancel₀ (pow_ne_zero j ht') (he.symm.trans ht)
  have hz' : (fun t => V (0,t)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
    Continuous.eventuallyEq_of_punctured_zero
      (hV.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const hz
  have hp' : P =ᶠ[𝓝 (0 : ℝ)] fun _ => A :=
    Continuous.eventuallyEq_of_punctured_zero hP continuous_const hP'
  obtain ⟨R,hR,heR⟩ := exists_joint_wavelength_taylor_expansion V hV 1
  refine ⟨fun h => R (h,h), hR.comp (contDiff_id.prodMk contDiff_id), ?_⟩
  filter_upwards [hz',hp'] with h hz hp
  have he := heR h h
  simp only [jointWavelengthTaylor, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_zero,
    iteratedDeriv_one, pow_zero, pow_one, one_mul] at he
  change V (h,h) = V (0,h) + h * P h + h^2 * R (h,h) at he
  change V (0,h) = 0 at hz
  rw [heq, show U (h,h) = V (h,h) from rfl, he, hz, hp, zero_add]
  rw [pow_succ, show h^(j+2) = h^j * h^2 by rw [pow_add]]
  ring

/-- The diagonal perturbation preserves every lower wavelength
derivative and changes the first admissible one by the transport term. -/
theorem iteratedDeriv_diagonal_difference
    (F G U : ℝ × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    {j n : ℕ} (hj : 0 < j) (hn : n ≤ j+1) (A : ℝ)
    (heq : ∀ t h, F (t,h) - G (t,h) = t^j * U (t,h))
    (hzero : ∀ᶠ t : ℝ in 𝓝 0, F (t,0) = G (t,0))
    (hfirst : ∀ᶠ t : ℝ in 𝓝 0,
      deriv (fun h => F (t,h)) 0 - deriv (fun h => G (t,h)) 0 = t^j * A) :
    iteratedDeriv n (fun h => F (h,h)) 0 = iteratedDeriv n (fun h => G (h,h)) 0 +
      if n = j+1 then ((j+1).factorial : ℝ) * A else 0 := by
  obtain ⟨W,hW,he⟩ := exists_diagonal_difference_factor F G U hF hG hU hj A heq hzero hfirst
  let P (h : ℝ) := A + h * W h
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := contDiff_const.add (contDiff_id.mul hW)
  have he' : (fun h => F (h,h)) - (fun h => G (h,h)) =ᶠ[𝓝 (0 : ℝ)]
      fun h => h^(j+1) * P h := by
    filter_upwards [he] with h hh
    change F (h,h) - G (h,h) = _
    dsimp only [P]
    rw [hh, pow_succ h (j+1)]
    ring
  have hd := he'.iteratedDeriv_eq n
  have hnF : ContDiffAt ℝ n (fun h => F (h,h)) 0 :=
    ((hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.prodMk contDiff_id)).contDiffAt
  have hnG : ContDiffAt ℝ n (fun h => G (h,h)) 0 :=
    ((hG.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.prodMk contDiff_id)).contDiffAt
  have hnP : ContDiffAt ℝ n P 0 := (hP.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedDeriv_sub hnF hnG, iteratedDeriv_wavelength_pow_mul_at_zero P n (j+1) hnP hn,
    show P 0 = A by simp [P]] at hd
  exact sub_eq_iff_eq_add'.mp hd

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_diagonal_difference_factor

#print axioms PLaplaceGenus.Wolff.iteratedDeriv_diagonal_difference
