import CauchyTransformSmoothConj
import HolChartForms
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# The conjugate Cauchy transform is a `∂̄`-derivative of a smoother potential

For continuous compactly supported data `A` of class `C^k`, the conjugate Cauchy transform
`L̄ A` (the planar right inverse of `∂`) is `∂̄ Ψ` for the explicit potential
`Ψ = -4 (G ⋆ Re A + i G ⋆ Im A)` built from the planar Newtonian kernel `G`, and `Ψ` is of class
`C^(k+1)` (`exists_dzbar_eq_cauchyTransformConj`). This is the one derivative gained by the
logarithmic potential, already for continuous data.
-/

open MeasureTheory Set Metric Function Filter ComplexConjugate ContinuousLinearMap TauCeti
open scoped Topology Convolution ContDiff

noncomputable section

namespace PLaplaceGenus

/-- The derivative of the Newtonian potential of continuous compactly supported real data, in
the direction `v`, as an integral against the locally integrable kernel derivative. -/
theorem hasFDerivAt_newton_apply {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (w : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (planarNewtonianKernel ⋆ g) L w ∧
      ∀ v, L v = ∫ t, fderiv ℝ planarNewtonianKernel t v * g (w - t) := by
  have hW := hasWeakFDerivOn_planarNewtonianKernel_convolution hg hgc ⊤
  have hu : ContinuousOn (planarNewtonianKernel ⋆ g) (⊤ : TopologicalSpace.Opens ℂ) :=
    (hgc.continuous_convolution_right _ locallyIntegrable_planarNewtonianKernel hg).continuousOn
  have hU : ContinuousOn (fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] g)
      (⊤ : TopologicalSpace.Opens ℂ) :=
    (hgc.continuous_convolution_right _ locallyIntegrable_fderiv_planarNewtonianKernel
      hg).continuousOn
  refine ⟨_, hW.hasFDerivAt_of_continuousOn hu hU (show w ∈ (⊤ : TopologicalSpace.Opens ℂ) from
    trivial), fun v => ?_⟩
  have hi : Integrable fun t ↦ g (w - t) • fderiv ℝ planarNewtonianKernel t :=
    locallyIntegrable_fderiv_planarNewtonianKernel.integrable_smul_left_of_hasCompactSupport
      (hg.comp (continuous_const.sub continuous_id) : Continuous fun t ↦ g (w - t))
      (hgc.comp_homeomorph (Homeomorph.subLeft w))
  rw [convolution_def]
  simp only [flip_apply, lsmul_apply]
  rw [ContinuousLinearMap.integral_apply hi]
  simp only [smul_apply, smul_eq_mul, mul_comm]

theorem integrable_fderiv_newton_mul {g : ℂ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (w v : ℂ) : Integrable fun t => fderiv ℝ planarNewtonianKernel t v * g (w - t) := by
  have hi : Integrable fun t ↦ g (w - t) • fderiv ℝ planarNewtonianKernel t :=
    locallyIntegrable_fderiv_planarNewtonianKernel.integrable_smul_left_of_hasCompactSupport
      (hg.comp (continuous_const.sub continuous_id) : Continuous fun t ↦ g (w - t))
      (hgc.comp_homeomorph (Homeomorph.subLeft w))
  refine (hi.apply_continuousLinearMap v).congr (Eventually.of_forall fun t => ?_)
  simp [smul_eq_mul, mul_comm]

/-- The kernel identity `∂_x G + i ∂_y G = -(2π)⁻¹ conj(t)⁻¹`. -/
theorem fderiv_newton_one_add_I (t : ℂ) :
    (fderiv ℝ planarNewtonianKernel t 1 : ℂ) + Complex.I * (fderiv ℝ planarNewtonianKernel t
      Complex.I : ℂ) = -(2 * Real.pi : ℂ)⁻¹ * (conj t)⁻¹ := by
  rw [fderiv_planarNewtonianKernel_apply, fderiv_planarNewtonianKernel_apply]
  have h1 : (inner ℝ t (1 : ℂ)) = t.re := by simp [Complex.inner]
  have h2 : (inner ℝ t Complex.I) = t.im := by simp [Complex.inner]
  rw [h1, h2]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hn : (‖t‖ ^ 2 : ℝ) = Complex.normSq t := by
      rw [Complex.normSq_eq_norm_sq]
    have hn0 : (Complex.normSq t : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.2 ht).ne'
    have hconj : (conj t)⁻¹ = t / (Complex.normSq t : ℂ) := by
      rw [Complex.inv_def, Complex.normSq_conj, Complex.conj_conj, div_eq_mul_inv]
      push_cast; ring
    rw [hconj, hn]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> field_simp

theorem dzbar_eq_half_fderiv_newton (G : ℂ → ℂ) (w : ℂ) :
    dzbar G w = (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + Complex.I * fderiv ℝ G w Complex.I) := by
  simp [dzbar, conjWirtingerDeriv_apply]

/-- The complex Newtonian potential `-4 (G ⋆ Re A + i G ⋆ Im A)`. -/
def newtonPot (A : ℂ → ℂ) (w : ℂ) : ℂ :=
  -4 * (((planarNewtonianKernel ⋆ fun z => (A z).re) w : ℂ) +
    Complex.I * ((planarNewtonianKernel ⋆ fun z => (A z).im) w : ℂ))

theorem contDiff_newtonPot {A : ℂ → ℂ} {k : ℕ} (hA : ContDiff ℝ k A)
    (hAc : HasCompactSupport A) : ContDiff ℝ (k + 1) (newtonPot A) := by
  have hre : ContDiff ℝ (k : ℕ∞) fun z => (A z).re := Complex.reCLM.contDiff.comp hA
  have him : ContDiff ℝ (k : ℕ∞) fun z => (A z).im := Complex.imCLM.contDiff.comp hA
  have hrec : HasCompactSupport fun z => (A z).re := hAc.comp_left (g := Complex.re) (by simp)
  have himc : HasCompactSupport fun z => (A z).im := hAc.comp_left (g := Complex.im) (by simp)
  have h1 := contDiff_succ_planarNewtonianKernel_convolution hre hrec
  have h2 := contDiff_succ_planarNewtonianKernel_convolution him himc
  have h1' : ContDiff ℝ (k + 1) (planarNewtonianKernel ⋆ fun z => (A z).re) := by
    exact_mod_cast h1
  have h2' : ContDiff ℝ (k + 1) (planarNewtonianKernel ⋆ fun z => (A z).im) := by
    exact_mod_cast h2
  unfold newtonPot
  exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp h1').add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2')))

/-- **`L̄ A = ∂̄ Ψ`** with `Ψ = newtonPot A`, for continuous compactly supported `A`. -/
theorem dzbar_newtonPot {A : ℂ → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A) (w : ℂ) :
    dzbar (newtonPot A) w = cauchyTransformConj A w := by
  have hre : Continuous fun z => (A z).re := Complex.continuous_re.comp hA
  have him : Continuous fun z => (A z).im := Complex.continuous_im.comp hA
  have hrec : HasCompactSupport fun z => (A z).re := hAc.comp_left (g := Complex.re) (by simp)
  have himc : HasCompactSupport fun z => (A z).im := hAc.comp_left (g := Complex.im) (by simp)
  obtain ⟨L1, hL1, hL1v⟩ := hasFDerivAt_newton_apply hre hrec w
  obtain ⟨L2, hL2, hL2v⟩ := hasFDerivAt_newton_apply him himc w
  have hD : HasFDerivAt (newtonPot A)
      ((-4 : ℂ) • ((Complex.ofRealCLM.comp L1) + Complex.I • (Complex.ofRealCLM.comp L2))) w := by
    have := ((Complex.ofRealCLM.hasFDerivAt.comp w hL1).add
      ((Complex.ofRealCLM.hasFDerivAt.comp w hL2).const_smul Complex.I)).const_smul (-4 : ℂ)
    refine this.congr_fderiv rfl |>.congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => by simp [newtonPot, smul_eq_mul]
  rw [dzbar_eq_half_fderiv_newton, hD.fderiv]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, hL1v, hL2v]
  rw [cauchyTransformConj_eq]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume w]
  simp only [sub_sub_cancel, smul_eq_mul]
  have i1 := (integrable_fderiv_newton_mul hre hrec w 1).ofReal (𝕜 := ℂ)
  have i2 := (integrable_fderiv_newton_mul him himc w 1).ofReal (𝕜 := ℂ)
  have i3 := (integrable_fderiv_newton_mul hre hrec w Complex.I).ofReal (𝕜 := ℂ)
  have i4 := (integrable_fderiv_newton_mul him himc w Complex.I).ofReal (𝕜 := ℂ)
  have hpt : ∀ t : ℂ, conj t⁻¹ * A (w - t) = -(2 * Real.pi : ℂ) *
      (((fderiv ℝ planarNewtonianKernel t 1 * (A (w - t)).re : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ planarNewtonianKernel t 1 * (A (w - t)).im : ℝ) : ℂ) +
        Complex.I * (((fderiv ℝ planarNewtonianKernel t Complex.I * (A (w - t)).re : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ planarNewtonianKernel t Complex.I * (A (w - t)).im : ℝ) : ℂ))) := by
    intro t
    have hk := fderiv_newton_one_add_I t
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hA' : A (w - t) = ((A (w - t)).re : ℂ) + Complex.I * ((A (w - t)).im : ℂ) :=
      (Complex.re_add_im _).symm.trans (by ring)
    have : (conj t)⁻¹ = -(2 * Real.pi : ℂ) * ((fderiv ℝ planarNewtonianKernel t 1 : ℂ) +
        Complex.I * (fderiv ℝ planarNewtonianKernel t Complex.I : ℂ)) := by
      rw [hk]; field_simp
    rw [map_inv₀, this]
    conv_lhs => rw [hA']
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_add (by exact i1.add (i2.const_mul _))
      (by exact (i3.add (i4.const_mul _)).const_mul _),
    integral_add (by exact i1) (by exact i2.const_mul _), integral_const_mul,
    integral_const_mul, integral_add (by exact i3) (by exact i4.const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- **Gain for the conjugate Cauchy transform.** For `C^k` compactly supported data `A`
(`k = 0`: continuous), `L̄ A = ∂̄ Ψ` for some `Ψ` of class `C^(k+1)`. -/
theorem exists_dzbar_eq_cauchyTransformConj {A : ℂ → ℂ} {k : ℕ} (hA : ContDiff ℝ k A)
    (hAc : HasCompactSupport A) :
    ∃ Ψ : ℂ → ℂ, ContDiff ℝ (k + 1) Ψ ∧ ∀ w, dzbar Ψ w = cauchyTransformConj A w :=
  ⟨newtonPot A, contDiff_newtonPot hA hAc, dzbar_newtonPot hA.continuous hAc⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.dzbar_newtonPot
#print axioms PLaplaceGenus.exists_dzbar_eq_cauchyTransformConj
