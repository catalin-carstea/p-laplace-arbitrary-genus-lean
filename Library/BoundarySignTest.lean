import BoundarySignTestAux
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# One-sided boundary oscillation lemma
-/

namespace PLaplaceGenus

open Set Filter Topology MeasureTheory Complex

@[fun_prop]
theorem bst_contDiff_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x => (f x : ℂ)) :=
  ofRealCLM.contDiff.comp hf

theorem bst_w_hasDerivAt_fst {χ θ : ℝ → ℝ} {φ : ℝ → ℂ} {χd θd : ℝ} {φd : ℂ} {t y x : ℝ}
    (hχ : HasDerivAt χ χd x) (hθ : HasDerivAt θ θd x) (hφ : HasDerivAt φ φd x) :
    HasDerivAt (fun x => (χ x : ℂ) * cexp (-I * t * ((θ x : ℂ) + (y : ℂ) * φ x)))
      ((χd : ℂ) * cexp (-I * t * ((θ x : ℂ) + (y : ℂ) * φ x)) +
        (χ x : ℂ) * cexp (-I * t * ((θ x : ℂ) + (y : ℂ) * φ x)) *
          (-I * t * ((θd : ℂ) + (y : ℂ) * φd))) x := by
  have h1 := hχ.ofReal_comp
  have h2 := (((hθ.ofReal_comp).add (hφ.const_mul (y : ℂ))).const_mul (-I * (t : ℂ))).cexp
  convert h1.mul h2 using 1
  simp only [Pi.add_apply]
  ring

theorem bst_w_hasDerivAt_snd {χ θ : ℝ → ℝ} {φ : ℝ → ℂ} {t y x : ℝ} :
    HasDerivAt (fun y : ℝ => (χ x : ℂ) * cexp (-I * t * ((θ x : ℂ) + (y : ℂ) * φ x)))
      ((χ x : ℂ) * cexp (-I * t * ((θ x : ℂ) + (y : ℂ) * φ x)) * (-I * t * φ x)) y := by
  have h := ((((hasDerivAt_id' y).ofReal_comp).mul_const (φ x)).const_add (θ x : ℂ)).const_mul
    (-I * (t : ℂ)) |>.cexp |>.const_mul (χ x : ℂ)
  convert h using 1
  push_cast
  ring

/-- **One-sided boundary oscillation lemma.** -/
theorem boundary_oscillation_deriv_nonneg
    {a b η C : ℝ} (hη : 0 < η)
    {μ : ℝ × ℝ → ℂ} (hμ : ContDiff ℝ 1 μ) (hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ 2 θ) {b₀ : ℝ → ℂ} (hb₀ : Continuous b₀)
    {β : ℝ → ℝ × ℝ → ℂ} (hβ : ∀ t, ContDiff ℝ 1 (β t))
    (hbound : ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      ‖β t p‖ ≤ C ∧ ‖fderiv ℝ (fun q => β t q * μ q) p (1, 0) - fderiv ℝ (β t) p (0, 1)‖ ≤ C)
    (hbdry : ∀ ε > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖β t (x, 0) - cexp (I * t * θ x) * b₀ x‖ ≤ ε) :
    ∀ x ∈ Ioo a b, b₀ x ≠ 0 → 0 ≤ deriv θ x := by
  intro x₁ hx₁ hb0
  by_contra hneg
  push Not at hneg
  -- regularity of `θ'`
  have hθ2 := (contDiff_succ_iff_deriv (n := 1) (f := θ) (𝕜 := ℝ)).1 hθ
  have hθdiff : Differentiable ℝ θ := hθ2.1
  have hθ' : ContDiff ℝ 1 (deriv θ) := hθ2.2.2
  set θ' := deriv θ with hθ'_def
  -- localisation
  set m₀ := (μ (x₁, 0)).im / 2 with hm₀
  set γ₀ := -θ' x₁ / 2 with hγ₀
  have hm₀pos : 0 < m₀ := by
    have := hμim x₁ (Ioo_subset_Icc_self hx₁); rw [hm₀]; linarith
  have hγ₀pos : 0 < γ₀ := by rw [hγ₀]; linarith
  have hμ0c : Continuous fun x : ℝ => (μ (x, 0)).im :=
    continuous_im.comp (hμ.continuous.comp (continuous_id.prodMk continuous_const))
  have e1 : ∀ᶠ x in 𝓝 x₁, θ' x < -γ₀ :=
    (hθ'.continuous.tendsto x₁).eventually (gt_mem_nhds (by rw [hγ₀]; linarith))
  have e2 : ∀ᶠ x in 𝓝 x₁, m₀ < (μ (x, 0)).im :=
    (hμ0c.tendsto x₁).eventually (lt_mem_nhds (by rw [hm₀]; linarith))
  have hb0pos : 0 < ‖b₀ x₁‖ := norm_pos_iff.2 hb0
  have e3 : ∀ᶠ x in 𝓝 x₁, dist (b₀ x) (b₀ x₁) < ‖b₀ x₁‖ / 2 :=
    Metric.tendsto_nhds.1 (hb₀.tendsto x₁) _ (by positivity)
  have e4 : ∀ᶠ x in 𝓝 x₁, x ∈ Ioo a b := Ioo_mem_nhds hx₁.1 hx₁.2
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
  set r := δ / 2 with hr_def
  have hr : 0 < r := by positivity
  set I₁ := Icc (x₁ - r) (x₁ + r) with hI₁
  have hI₁P : ∀ x ∈ I₁, θ' x < -γ₀ ∧ m₀ < (μ (x, 0)).im ∧ dist (b₀ x) (b₀ x₁) < ‖b₀ x₁‖ / 2
      ∧ x ∈ Ioo a b := by
    intro x hx
    apply hδP
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  set Q := I₁ ×ˢ Icc (0 : ℝ) η with hQ
  have hQsub : Q ⊆ Icc a b ×ˢ Icc 0 η := fun p hp =>
    ⟨Ioo_subset_Icc_self (hI₁P p.1 hp.1).2.2.2, hp.2⟩
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQconv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hx₁Q : ((x₁, 0) : ℝ × ℝ) ∈ Q :=
    ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hη.le⟩⟩
  -- the phase
  set φ : ℝ → ℂ := fun x => μ (x, 0) * (θ' x : ℂ) with hφ_def
  have hφ : ContDiff ℝ 1 φ :=
    (hμ.comp (contDiff_id.prodMk contDiff_const)).mul (bst_contDiff_ofReal hθ')
  set γ := min 1 (m₀ * γ₀) with hγ_def
  have hγ : 0 < γ := lt_min one_pos (mul_pos hm₀pos hγ₀pos)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  have hφim : ∀ x ∈ I₁, (φ x).im ≤ -γ := by
    intro x hx
    obtain ⟨h1, h2, -, -⟩ := hI₁P x hx
    have : (φ x).im = (μ (x, 0)).im * θ' x := by simp [hφ_def]
    rw [this]
    have : (μ (x, 0)).im * θ' x ≤ -(m₀ * γ₀) := by nlinarith
    linarith [min_le_right 1 (m₀ * γ₀)]
  -- cut-off and test function
  set χ : ℝ → ℝ := fun x => r ^ 2 - (x - x₁) ^ 2 with hχ_def
  have hχC : ContDiff ℝ 1 χ := by rw [hχ_def]; fun_prop
  have hχd : ∀ x, HasDerivAt χ (-(2 * (x - x₁))) x := by
    intro x
    have := HasDerivAt.const_sub (r ^ 2) (HasDerivAt.pow (HasDerivAt.sub_const x₁ (hasDerivAt_id' x)) 2)
    convert this using 1
    simp
  have hχbd : ∀ x ∈ I₁, |χ x| ≤ r ^ 2 := by
    intro x hx
    have h1 : (x - x₁) ^ 2 ≤ r ^ 2 := by
      exact sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - x₁)]
  have hχdbd : ∀ x ∈ I₁, |-(2 * (x - x₁))| ≤ 2 * r := by
    intro x hx
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hχend1 : χ (x₁ + r) = 0 := by simp [hχ_def]
  have hχend2 : χ (x₁ - r) = 0 := by simp [hχ_def]
  set w : ℝ → ℝ × ℝ → ℂ := fun t p =>
    (χ p.1 : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) with hw_def
  have hwC : ∀ t, ContDiff ℝ 1 (w t) := by
    intro t
    have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by norm_num)
    rw [hw_def]; fun_prop
  have hχnn : ∀ x ∈ I₁, 0 ≤ χ x := by
    intro x hx
    have h1 : (x - x₁) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
    simp only [hχ_def]; linarith
  have hθ'bd := isCompact_Icc.exists_bound_of_continuousOn (s := I₁) hθ'.continuous.continuousOn
  obtain ⟨Mθ, hMθ⟩ := hθ'bd
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := I₁)
    (hφ.continuous_deriv le_rfl).continuousOn
  obtain ⟨Mμ, hMμ⟩ := hQc.exists_bound_of_continuousOn hμ.continuous.continuousOn
  obtain ⟨L, hL⟩ := hQc.exists_bound_of_continuousOn
    (hμ.continuous_fderiv one_ne_zero).continuousOn
  have hx₁I : x₁ ∈ I₁ := ⟨by linarith, by linarith⟩
  have hMθ0 : 0 ≤ Mθ := (norm_nonneg _).trans (hMθ x₁ hx₁I)
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ x₁ hx₁I)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ hx₁Q)
  have hC0 : 0 ≤ C := by
    obtain ⟨t, ht⟩ := hbound.exists
    exact (norm_nonneg _).trans (ht _ (hQsub hx₁Q)).1
  have hμμ : ∀ p ∈ Q, ‖μ p - μ (p.1, 0)‖ ≤ L * p.2 := by
    intro p hp
    have hp0 : ((p.1, 0) : ℝ × ℝ) ∈ Q := ⟨hp.1, ⟨le_rfl, hη.le⟩⟩
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hμ.differentiable one_ne_zero q)
      hL hQconv hp0 hp
    have heq : p - (p.1, 0) = ((0 : ℝ), p.2) := by ext <;> simp
    rw [heq, Prod.norm_def] at this
    simpa [abs_of_nonneg hp.2.1, max_eq_right hp.2.1] using this
  -- the oscillating factor
  have hEbd : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ Q,
      ‖cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1))‖ ≤ Real.exp (-(γ * (t * p.2))) := by
    intro t ht p hp
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have h1 := hφim p.1 hp.1
    have h2 : 0 ≤ t * p.2 := mul_nonneg ht hp.2.1
    simp only [neg_mul, neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_zero, one_mul, add_re, mul_im, add_im, zero_add, zero_sub]
    nlinarith
  have hwbd : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ Q, ‖w t p‖ ≤ r ^ 2 * Real.exp (-(γ * (t * p.2))) := by
    intro t ht p hp
    simp only [hw_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hχbd _ hp.1) (hEbd t ht p hp) (norm_nonneg _) (by positivity)
  -- the 1-form coefficients
  set f : ℝ → ℝ × ℝ → ℂ := fun t p => w t p * (β t p * μ p) with hf_def
  set g : ℝ → ℝ × ℝ → ℂ := fun t p => -(w t p * β t p) with hg_def
  have hfC : ∀ t, ContDiff ℝ 1 (f t) := fun t => (hwC t).mul ((hβ t).mul hμ)
  have hgC : ∀ t, ContDiff ℝ 1 (g t) := fun t => ((hwC t).mul (hβ t)).neg
  set div : ℝ → ℝ × ℝ → ℂ := fun t p => fderiv ℝ (f t) p (1, 0) + fderiv ℝ (g t) p (0, 1)
    with hdiv_def
  have hdivEq : ∀ t p, div t p =
      (χ p.1 : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) *
          (fderiv ℝ (fun q => β t q * μ q) p (1, 0) - fderiv ℝ (β t) p (0, 1)) +
        β t p * (μ p * (((-(2 * (p.1 - x₁)) : ℝ) : ℂ) *
            cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) +
          (χ p.1 : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) *
            (-I * t * ((θ' p.1 : ℂ) + (p.2 : ℂ) * deriv φ p.1)))
          - (χ p.1 : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) *
            (-I * t * (μ (p.1, 0) * (θ' p.1 : ℂ)))) := by
    intro t p
    have hwd : DifferentiableAt ℝ (w t) p := (hwC t).differentiable one_ne_zero p
    have hβd : DifferentiableAt ℝ (β t) p := (hβ t).differentiable one_ne_zero p
    have hbm : DifferentiableAt ℝ (fun q => β t q * μ q) p :=
      ((hβ t).mul hμ).differentiable one_ne_zero p
    have hfd : HasFDerivAt (fun p => w t p * (β t p * μ p)) _ p :=
      hwd.hasFDerivAt.mul hbm.hasFDerivAt
    have hgd : HasFDerivAt (fun p => -(w t p * β t p)) _ p :=
      (hwd.hasFDerivAt.mul hβd.hasFDerivAt).neg
    have hw1 : fderiv ℝ (w t) p (1, 0) =
        (((-(2 * (p.1 - x₁)) : ℝ) : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) +
          (χ p.1 : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) *
            (-I * t * ((θ' p.1 : ℂ) + (p.2 : ℂ) * deriv φ p.1))) := by
      rw [bst_fderiv_fst hwd]
      exact (bst_w_hasDerivAt_fst (hχd p.1) (hθdiff p.1).hasDerivAt
        ((hφ.differentiable one_ne_zero) p.1).hasDerivAt).deriv
    have hw2 : fderiv ℝ (w t) p (0, 1) =
        (χ p.1 : ℂ) * cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)) *
            (-I * t * (μ (p.1, 0) * (θ' p.1 : ℂ))) := by
      rw [bst_fderiv_snd hwd]
      exact bst_w_hasDerivAt_snd.deriv
    simp only [hdiv_def, hf_def, hg_def]
    rw [hfd.fderiv, hgd.fderiv]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, hw1, hw2]
    simp only [hw_def]
    ring
  -- Green's identity on the rectangle
  have hQeq : Icc ((x₁ - r, 0) : ℝ × ℝ) (x₁ + r, η) = Q := (Icc_prod_Icc _ _ _ _).symm
  set B : ℝ → ℂ := fun t => ∫ x in (x₁ - r)..(x₁ + r), w t (x, 0) * β t (x, 0) with hB_def
  set T : ℝ → ℂ := fun t => ∫ x in (x₁ - r)..(x₁ + r), w t (x, η) * β t (x, η) with hT_def
  set D : ℝ → ℂ := fun t => ∫ p in Q, div t p with hD_def
  have hgreen : ∀ t, B t = D t + T t := by
    intro t
    have hle : ((x₁ - r, 0) : ℝ × ℝ) ≤ (x₁ + r, η) := Prod.mk_le_mk.2 ⟨by linarith, hη.le⟩
    have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (f t) (g t)
      (fderiv ℝ (f t)) (fderiv ℝ (g t)) _ _ hle (hfC t).continuous.continuousOn
      (hgC t).continuous.continuousOn
      (fun p _ => ((hfC t).differentiable one_ne_zero p).hasFDerivAt)
      (fun p _ => ((hgC t).differentiable one_ne_zero p).hasFDerivAt)
      ((((hfC t).continuous_fderiv one_ne_zero).clm_apply continuous_const).add
        (((hgC t).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrableOn_Icc
    have h1 : (∫ y in (0 : ℝ)..η, f t (x₁ + r, y)) = 0 := by
      simp [hf_def, hw_def, hχend1]
    have h2 : (∫ y in (0 : ℝ)..η, f t (x₁ - r, y)) = 0 := by
      simp [hf_def, hw_def, hχend2]
    rw [hQeq] at key
    simp only [h1, h2, add_zero, sub_zero, hg_def, intervalIntegral.integral_neg] at key
    simp only [hB_def, hT_def, hD_def, hdiv_def, hg_def]
    rw [key]
    ring
  -- the area term tends to zero
  set A := r ^ 2 * C + C * (Mμ * (2 * r)) + C * (r ^ 2 * (L * Mθ + Mμ * Mφ)) with hA_def
  have hdivbd : ∀ t : ℝ, 0 ≤ t → (∀ p ∈ Icc a b ×ˢ Icc 0 η, ‖β t p‖ ≤ C ∧
      ‖fderiv ℝ (fun q => β t q * μ q) p (1, 0) - fderiv ℝ (β t) p (0, 1)‖ ≤ C) →
      ∀ p ∈ Q, ‖div t p‖ ≤ A * ((1 + t * p.2) * Real.exp (-(γ * (t * p.2)))) := by
    intro t ht hbt p hp
    rw [hdivEq t p]
    have hθb : |θ' p.1| ≤ Mθ := by rw [← Real.norm_eq_abs]; exact hMθ _ hp.1
    have key := bst_pointwise_bound
      (E := cexp (-I * t * ((θ p.1 : ℂ) + (p.2 : ℂ) * φ p.1)))
      (D1 := fderiv ℝ (fun q => β t q * μ q) p (1, 0) - fderiv ℝ (β t) p (0, 1))
      (β := β t p) (μ := μ p) (μ0 := μ (p.1, 0)) (φd := deriv φ p.1) (χ := χ p.1)
      (χd := -(2 * (p.1 - x₁))) (θd := θ' p.1) (t := t) (y := p.2)
      (e := Real.exp (-(γ * (t * p.2)))) (C := C) (r := r) (Mμ := Mμ) (L := L) (Mθ := Mθ)
      (Mφ := Mφ) (hEbd t ht p hp) (hχbd _ hp.1) (hχdbd _ hp.1)
      (hbt p (hQsub hp)).2 (hbt p (hQsub hp)).1 (hMμ p hp) (hμμ p hp)
      hθb (hMφ _ hp.1) ht hp.2.1 hC0 hr.le hL0 hMθ0 hMφ0
    refine le_of_le_of_eq (le_of_eq_of_le ?_ key) ?_
    · rfl
    · rw [hA_def]; ring
  have hDint : ∀ t : ℝ, (∫ p in Q, A * ((1 + t * p.2) * Real.exp (-(γ * (t * p.2))))) =
      (∫ _ in I₁, A) * ∫ y in Icc 0 η, (1 + t * y) * Real.exp (-(γ * (t * y))) := by
    intro t
    rw [hQ, Measure.volume_eq_prod]
    exact setIntegral_prod_mul (fun _ => A) (fun y => (1 + t * y) * Real.exp (-(γ * (t * y))))
      _ _
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have hJ := (bst_decay_tendsto (η := η) hγ hγ1).const_mul (∫ _ in I₁, A)
    rw [mul_zero] at hJ
    refine squeeze_zero_norm' ?_ hJ
    filter_upwards [hbound, eventually_ge_atTop 0] with t hbt ht
    rw [← hDint t]
    refine norm_integral_le_of_norm_le
      (ContinuousOn.integrableOn_compact hQc (by fun_prop)) ?_
    exact (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
      (Eventually.of_forall fun p hp => hdivbd t ht hbt p hp)
  -- the top edge tends to zero
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => γ * (t * η)) atTop atTop :=
      (tendsto_id.atTop_mul_const hη).const_mul_atTop hγ
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (r ^ 2 * C)).mul_const
      |x₁ + r - (x₁ - r)|
    rw [mul_zero, zero_mul] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hbound, eventually_ge_atTop 0] with t hbt ht
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    have hp : ((x, η) : ℝ × ℝ) ∈ Q := ⟨⟨hx.1.le, hx.2⟩, ⟨hη.le, le_rfl⟩⟩
    rw [norm_mul]
    calc ‖w t (x, η)‖ * ‖β t (x, η)‖ ≤ (r ^ 2 * Real.exp (-(γ * (t * η)))) * C :=
          mul_le_mul (hwbd t ht _ hp) (hbt _ (hQsub hp)).1 (norm_nonneg _) (by positivity)
      _ = r ^ 2 * C * (Function.comp Real.exp (fun t => -(γ * (t * η))) t) := by
          simp only [Function.comp]; ring
  -- the bottom edge converges to `∫ χ b₀`
  have hwc0 : ∀ t, Continuous fun x : ℝ => w t (x, 0) * β t (x, 0) := fun t =>
    ((hwC t).continuous.comp (continuous_id.prodMk continuous_const)).mul
      ((hβ t).continuous.comp (continuous_id.prodMk continuous_const))
  have hχb₀c : Continuous fun x : ℝ => (χ x : ℂ) * b₀ x :=
    (continuous_ofReal.comp hχC.continuous).mul hb₀
  set Lim : ℂ := ∫ x in (x₁ - r)..(x₁ + r), (χ x : ℂ) * b₀ x with hLim_def
  have hBlim : Tendsto B atTop (𝓝 Lim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := r ^ 2 * |x₁ + r - (x₁ - r)| + 1 with hK_def
    have hK : 0 < K := by positivity
    filter_upwards [hbdry (ε / (2 * K)) (by positivity)] with t ht
    rw [dist_eq_norm]
    have hsub : B t - Lim = ∫ x in (x₁ - r)..(x₁ + r),
        (w t (x, 0) * β t (x, 0) - (χ x : ℂ) * b₀ x) :=
      (intervalIntegral.integral_sub ((hwc0 t).intervalIntegrable _ _)
        (hχb₀c.intervalIntegrable _ _)).symm
    rw [hsub]
    have hpt : ∀ x ∈ uIoc (x₁ - r) (x₁ + r),
        ‖w t (x, 0) * β t (x, 0) - (χ x : ℂ) * b₀ x‖ ≤ r ^ 2 * (ε / (2 * K)) := by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      have hxI : x ∈ I₁ := ⟨hx.1.le, hx.2⟩
      have hxab : x ∈ Icc a b := Ioo_subset_Icc_self (hI₁P x hxI).2.2.2
      have hz : cexp (I * t * θ x) ≠ 0 := Complex.exp_ne_zero _
      have hE0 : w t (x, 0) = (χ x : ℂ) * (cexp (I * t * θ x))⁻¹ := by
        simp only [hw_def]
        rw [← Complex.exp_neg]
        congr 2
        push_cast
        ring
      have hnorm : ‖(cexp (I * t * θ x))⁻¹‖ = 1 := by
        rw [norm_inv, Complex.norm_exp]
        simp
      have halg : (χ x : ℂ) * (cexp (I * t * θ x))⁻¹ * β t (x, 0) - (χ x : ℂ) * b₀ x =
          (χ x : ℂ) * (cexp (I * t * θ x))⁻¹ * (β t (x, 0) - cexp (I * t * θ x) * b₀ x) := by
        field_simp
      rw [hE0, halg, norm_mul, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hχbd x hxI) (ht x hxab) (norm_nonneg _) (by positivity)
    calc _ ≤ r ^ 2 * (ε / (2 * K)) * |x₁ + r - (x₁ - r)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = (r ^ 2 * |x₁ + r - (x₁ - r)|) * (ε / (2 * K)) := by ring
      _ ≤ K * (ε / (2 * K)) := by gcongr; rw [hK_def]; linarith
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  -- the limit is nonzero
  have hχpos : 0 < ∫ x in (x₁ - r)..(x₁ + r), χ x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hχC.continuous.intervalIntegrable _ _) (fun x hx => ?_) (by linarith)
    have h1 : 0 < r - (x - x₁) := by linarith [hx.2]
    have h2 : 0 < r + (x - x₁) := by linarith [hx.1]
    simp only [hχ_def]
    nlinarith [mul_pos h1 h2]
  have hLne : Lim ≠ 0 := by
    intro hL0'
    have hsplit : Lim - b₀ x₁ * ((∫ x in (x₁ - r)..(x₁ + r), χ x : ℝ) : ℂ) =
        ∫ x in (x₁ - r)..(x₁ + r), (χ x : ℂ) * (b₀ x - b₀ x₁) := by
      rw [← intervalIntegral.integral_ofReal]
      rw [hLim_def, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hχb₀c.intervalIntegrable _ _)
          ((Continuous.intervalIntegrable (by fun_prop) _ _))]
      congr 1
      funext x
      ring
    have hbd : ‖∫ x in (x₁ - r)..(x₁ + r), (χ x : ℂ) * (b₀ x - b₀ x₁)‖ ≤
        ∫ x in (x₁ - r)..(x₁ + r), χ x * (‖b₀ x₁‖ / 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun x hx => ?_)
        ((hχC.continuous.mul continuous_const).intervalIntegrable _ _)
      have hxI : x ∈ I₁ := ⟨hx.1.le, hx.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχnn x hxI)]
      have := (hI₁P x hxI).2.2.1
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_left this.le (hχnn x hxI)
    rw [intervalIntegral.integral_mul_const, ← hsplit, hL0', zero_sub, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hχpos.le] at hbd
    nlinarith
  -- conclusion
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have := hDlim.add hTlim
    rw [add_zero] at this
    exact this.congr fun t => (hgreen t).symm
  exact hLne (tendsto_nhds_unique hBlim hB0)

end PLaplaceGenus

#print axioms PLaplaceGenus.boundary_oscillation_deriv_nonneg
