import HolomorphicTraceSign
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Transfer of a holomorphic trace: boundary asymptotics of `B_t` (Lemma 9)

Derivation of the boundary hypothesis (ii) of
`holomorphicTrace_boundary_claim_chart` from the exponential solutions.

* `wirtD L = (L 1 - i L i)/2` is the `dz`-coefficient (`∂`-part) of a real
  linear map `L : ℂ → ℂ`; the tangential pullback of the `(1,0)`-form
  `s ∂v` along a boundary curve with velocity `V` is `s · wirtD (dv) · V`.
* `cgo_pullback_eq` : for `v = σ e^{kF}(1 + r)` with `sσ = 1` and `F`
  holomorphic, `s · wirtD (dv) · V = k e^{kF} (F' V + ρ)` with explicit `ρ`;
  `cgo_pullback_rho_le` bounds `ρ`.
* `cgo_boundary_asymptotics` : with `B_t = (εt)⁻¹ e^{-εtH} A₂`, `A₂|∂ = A₁|∂`
  (the equality (measured) of the two tangential restrictions), `A₁ = s₁∂v₁`,
  `v₁ = s₁⁻¹ e^{εtF}(1 + r)`, `‖r‖ → 0` and `t⁻¹‖dr‖ → 0` on the boundary,
  `F|∂ = u + i w` and `H|∂ = h + i h̃` with `h = u` on the boundary:
  `B_t|∂ = e^{iεt(w - h̃)} (d_∂F + o(1))` uniformly, in exactly the form of the
  hypothesis `hbdry` of `holomorphicTrace_boundary_claim_chart`.
* `holomorphicTrace_boundary_claim_chart_of_cgo` : the chart-local claim
  `dw|∂ = (⋆₂dh)|∂` from these primitive inputs.
-/

namespace PLaplaceGenus

open Set Filter Topology Complex

/-- The `dz`-coefficient of a real-linear map `ℂ → ℂ`. -/
noncomputable def wirtD (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

theorem norm_wirtD_le (L : ℂ →L[ℝ] ℂ) : ‖wirtD L‖ ≤ ‖L‖ := by
  unfold wirtD
  rw [norm_div, Complex.norm_two]
  have h1 : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm 1
  have h2 : ‖L I‖ ≤ ‖L‖ := by simpa using L.le_opNorm I
  have h3 : ‖L 1 - I * L I‖ ≤ ‖L 1‖ + ‖L I‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The tangential pullback of `s ∂v` for `v = σ e^{kF}(1 + r)`. -/
theorem cgo_pullback_eq {k : ℂ} (hk : k ≠ 0) {p F' : ℂ} {σ F r : ℂ → ℂ}
    {Lσ Lr : ℂ →L[ℝ] ℂ} (hσ : HasFDerivAt σ Lσ p) (hF : HasDerivAt F F' p)
    (hr : HasFDerivAt r Lr p) {s : ℂ} (hs : s * σ p = 1) (V : ℂ) :
    s * wirtD (fderiv ℝ (fun z => σ z * cexp (k * F z) * (1 + r z)) p) * V =
      k * cexp (k * F p) *
        (F' * V + (s * wirtD Lσ * (1 + r p) + k * F' * r p + wirtD Lr) * V / k) := by
  have hE : HasFDerivAt (fun z => cexp (k * F z))
      ((((1 : ℂ →L[ℂ] ℂ).smulRight (cexp (k * F p) * (k * F'))).restrictScalars ℝ)) p :=
    ((hF.const_mul k).cexp).hasFDerivAt.restrictScalars ℝ
  have h1 := hσ.mul hE
  have h2 := h1.mul (hr.const_add 1)
  have hv : (fun z => σ z * cexp (k * F z) * (1 + r z)) =
      (σ * fun z => cexp (k * F z)) * (fun z => 1 + r z) := rfl
  rw [hv, h2.fderiv]
  unfold wirtD
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, Pi.mul_apply]
  field_simp
  have hI : I * I = -1 := I_mul_I
  linear_combination (V * ((Lr 1 - I * Lr I) + (1 + r p) * k * F' * (1 - I * I))) * hs -
    (V * (1 + r p) * k * F') * hI

/-- Bound on the remainder of `cgo_pullback_eq`. -/
theorem cgo_pullback_rho_le {k s F' r₀ V : ℂ} (hk : k ≠ 0) (Lσ Lr : ℂ →L[ℝ] ℂ) :
    ‖(s * wirtD Lσ * (1 + r₀) + k * F' * r₀ + wirtD Lr) * V / k‖ ≤
      (‖s‖ * ‖Lσ‖ * (1 + ‖r₀‖) + ‖k‖ * ‖F'‖ * ‖r₀‖ + ‖Lr‖) * ‖V‖ / ‖k‖ := by
  rw [norm_div, norm_mul]
  have hkp : 0 < ‖k‖ := norm_pos_iff.2 hk
  gcongr
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_wirtD_le Lr)
  · rw [norm_mul, norm_mul]
    gcongr
    · exact norm_wirtD_le Lσ
    · exact (norm_add_le _ _).trans (by rw [norm_one])
  · rw [norm_mul, norm_mul]

/-- **Boundary asymptotics of `B_t`.** With `B_t = (εt)⁻¹ e^{-εtH} A₂`, the
boundary equality `A₂|∂ = (s₁ ∂v₁)|∂` (from (measured)), the exponential
solutions `v₁ = s₁⁻¹ e^{εtF}(1 + r)` with `‖r‖ → 0`, `t⁻¹‖dr‖ → 0` on the
boundary, `F|∂ = u + i w`, `H|∂ = h + i h̃` and `h = u` on the boundary, the
boundary values are `e^{iεt(w - h̃)} (d_∂F + o(1))` uniformly on the segment,
where `d_∂F = F'(γ) γ'` in the boundary parameter. -/
theorem cgo_boundary_asymptotics {a b M : ℝ} (hM : 0 ≤ M)
    {γ γ' : ℝ → ℂ} {F σ s : ℂ → ℂ} {Lσ : ℂ → ℂ →L[ℝ] ℂ}
    (hF : ∀ x ∈ Icc a b, DifferentiableAt ℂ F (γ x))
    (hσ : ∀ x ∈ Icc a b, HasFDerivAt σ (Lσ (γ x)) (γ x))
    (hsσ : ∀ x ∈ Icc a b, s (γ x) * σ (γ x) = 1)
    (hbd : ∀ x ∈ Icc a b, ‖s (γ x)‖ ≤ M ∧ ‖Lσ (γ x)‖ ≤ M ∧ ‖deriv F (γ x)‖ ≤ M ∧ ‖γ' x‖ ≤ M)
    {u w h ht : ℝ → ℝ} (hFb : ∀ x ∈ Icc a b, F (γ x) = (u x : ℂ) + I * (w x : ℂ))
    (hhu : ∀ x ∈ Icc a b, h x = u x)
    {r : ℝ → ℝ → ℂ → ℂ} (hr : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (r ε t) (γ x))
    (hr0 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖r ε t (γ x)‖ ≤ δ)
    (hr1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖fderiv ℝ (r ε t) (γ x)‖ ≤ δ * t)
    {A₂ : ℝ → ℝ → ℝ → ℂ}
    (hmeas : ∀ ε t, ∀ x ∈ Icc a b, A₂ ε t x = s (γ x) *
      wirtD (fderiv ℝ (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) *
        γ' x)
    {β : ℝ → ℝ → ℝ × ℝ → ℂ}
    (hβ : ∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = ((ε * t : ℝ) : ℂ)⁻¹ *
      cexp (-((ε * t : ℝ) : ℂ) * ((h x : ℂ) + I * (ht x : ℂ))) * A₂ ε t x) :
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖β ε t (x, 0) - cexp (I * ε * t * ((w x - ht x : ℝ) : ℂ)) * (deriv F (γ x) * γ' x)‖
        ≤ δ := by
  intro ε hε δ hδ
  have hεn : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  set δ' := min 1 (δ / (2 * (M + 1) ^ 2)) with hδ'_def
  have hδ'0 : 0 < δ' := lt_min one_pos (by positivity)
  have hδ'1 : δ' ≤ 1 := min_le_left _ _
  have hδ'2 : δ' * (2 * (M + 1) ^ 2) ≤ δ := by
    have := min_le_right 1 (δ / (2 * (M + 1) ^ 2))
    rw [← hδ'_def] at this
    have hpos : 0 < 2 * (M + 1) ^ 2 := by positivity
    calc δ' * (2 * (M + 1) ^ 2) ≤ δ / (2 * (M + 1) ^ 2) * (2 * (M + 1) ^ 2) := by gcongr
      _ = δ := by field_simp
  filter_upwards [hr0 ε hε δ' hδ'0, hr1 ε hε δ' hδ'0, eventually_ge_atTop (4 * M ^ 3 / δ + 1)]
    with t ht0 ht1 htT x hx
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) htT
  set k : ℂ := ((ε * t : ℝ) : ℂ) with hk_def
  have hknorm : ‖k‖ = t := by
    rw [hk_def, Complex.norm_real, Real.norm_eq_abs, abs_mul, hεn, one_mul, abs_of_pos htpos]
  have hk : k ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hknorm; linarith
  obtain ⟨hs, hL, hF', hV⟩ := hbd x hx
  have hpull := cgo_pullback_eq hk (hσ x hx) (hF x hx).hasDerivAt
    ((hr ε t x hx).hasFDerivAt) (hsσ x hx) (γ' x)
  set ρ := (s (γ x) * wirtD (Lσ (γ x)) * (1 + r ε t (γ x)) + k * deriv F (γ x) * r ε t (γ x) +
    wirtD (fderiv ℝ (r ε t) (γ x))) * γ' x / k with hρ_def
  have hphase : (k)⁻¹ * cexp (-k * ((h x : ℂ) + I * (ht x : ℂ))) * (k * cexp (k * F (γ x))) =
      cexp (I * ε * t * ((w x - ht x : ℝ) : ℂ)) := by
    rw [mul_comm k (cexp _), ← mul_assoc, mul_assoc _ _ (cexp _), ← Complex.exp_add,
      mul_comm _ k, ← mul_assoc, mul_inv_cancel₀ hk, one_mul, hFb x hx, hhu x hx, hk_def]
    congr 1
    push_cast
    ring
  have hβx : β ε t (x, 0) = cexp (I * ε * t * ((w x - ht x : ℝ) : ℂ)) *
      (deriv F (γ x) * γ' x + ρ) := by
    rw [hβ ε t x hx, hmeas ε t x hx, hpull, ← hphase]
    ring
  rw [hβx, mul_add, add_sub_cancel_left, norm_mul]
  have hu1 : ‖cexp (I * ε * t * ((w x - ht x : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hu1, one_mul]
  have hρb := cgo_pullback_rho_le (s := s (γ x)) (F' := deriv F (γ x)) (r₀ := r ε t (γ x))
    (V := γ' x) hk (Lσ (γ x)) (fderiv ℝ (r ε t) (γ x))
  rw [← hρ_def, hknorm] at hρb
  refine hρb.trans ?_
  have hr0x := ht0 x hx
  have hr1x := ht1 x hx
  have hnum : (‖s (γ x)‖ * ‖Lσ (γ x)‖ * (1 + ‖r ε t (γ x)‖) + t * ‖deriv F (γ x)‖ *
      ‖r ε t (γ x)‖ + ‖fderiv ℝ (r ε t) (γ x)‖) * ‖γ' x‖ ≤
      (M * M * 2 + t * M * δ' + δ' * t) * M := by
    gcongr
    · linarith
  have hfin : (M * M * 2 + t * M * δ' + δ' * t) * M / t ≤ δ := by
    rw [div_le_iff₀ htpos]
    have h1 : 2 * M ^ 3 ≤ δ / 2 * t := by
      have : 4 * M ^ 3 / δ ≤ t := by linarith
      rw [div_le_iff₀ hδ] at this
      nlinarith
    have h2 : (M * δ' + δ') * M ≤ δ / 2 := by nlinarith
    nlinarith
  exact (div_le_div_of_nonneg_right hnum htpos.le).trans hfin

/-- **Chart-local claim of Lemma 9 from the exponential solutions.** Combines
`cgo_boundary_asymptotics` with `holomorphicTrace_boundary_claim_chart_of_analytic`:
`dw|∂ = (⋆₂dh)|∂` on the boundary segment. Here `β ε t` are the chart
coefficients of `B_t = (εt)⁻¹ e^{-εtH} A₂` on the half-strip of surface 2, `γ`
is the boundary arc in a chart of surface 1 with velocity `γ' ≠ 0`, and `F` is
analytic and nonconstant on a connected neighbourhood `U` of the arc. -/
theorem holomorphicTrace_boundary_claim_chart_of_cgo
    {a b η C M : ℝ} (hab : a < b) (hη : 0 < η) (hM : 0 ≤ M)
    {μ : ℝ × ℝ → ℂ} (hμ : ContDiff ℝ 1 μ) (hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im)
    {u w h ht starDh : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (hht : ContDiff ℝ 2 ht)
    (hstar : ∀ x ∈ Icc a b, HasDerivAt ht (starDh x) x)
    {U : Set ℂ} (hU : IsPreconnected U)
    {F σ s : ℂ → ℂ} (hFU : AnalyticOnNhd ℂ F U) (hnc : ∃ z ∈ U, deriv F z ≠ 0)
    {γ γ' : ℝ → ℂ} (hγ : Continuous γ) (hγU : ∀ x ∈ Icc a b, γ x ∈ U)
    (hγinj : InjOn γ (Ioo a b)) (hγ' : ∀ x ∈ Ioo a b, γ' x ≠ 0)
    (hb₀ : Continuous fun x => deriv F (γ x) * γ' x)
    {Lσ : ℂ → ℂ →L[ℝ] ℂ}
    (hσ : ∀ x ∈ Icc a b, HasFDerivAt σ (Lσ (γ x)) (γ x))
    (hsσ : ∀ x ∈ Icc a b, s (γ x) * σ (γ x) = 1)
    (hbd : ∀ x ∈ Icc a b, ‖s (γ x)‖ ≤ M ∧ ‖Lσ (γ x)‖ ≤ M ∧ ‖deriv F (γ x)‖ ≤ M ∧ ‖γ' x‖ ≤ M)
    (hFb : ∀ x ∈ Icc a b, F (γ x) = (u x : ℂ) + I * (w x : ℂ))
    (hhu : ∀ x ∈ Icc a b, h x = u x)
    {r : ℝ → ℝ → ℂ → ℂ} (hr : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (r ε t) (γ x))
    (hr0 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖r ε t (γ x)‖ ≤ δ)
    (hr1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖fderiv ℝ (r ε t) (γ x)‖ ≤ δ * t)
    {A₂ : ℝ → ℝ → ℝ → ℂ}
    (hmeas : ∀ ε t, ∀ x ∈ Icc a b, A₂ ε t x = s (γ x) *
      wirtD (fderiv ℝ (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) *
        γ' x)
    {β : ℝ → ℝ → ℝ × ℝ → ℂ} (hβC : ∀ ε t, ContDiff ℝ 1 (β ε t))
    (hβ : ∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = ((ε * t : ℝ) : ℂ)⁻¹ *
      cexp (-((ε * t : ℝ) : ℂ) * ((h x : ℂ) + I * (ht x : ℂ))) * A₂ ε t x)
    (hbound : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      ‖β ε t p‖ ≤ C ∧
        ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤ C) :
    ∀ x ∈ Icc a b, deriv w x = starDh x := by
  have hF : ∀ x ∈ Icc a b, DifferentiableAt ℂ F (γ x) := fun x hx =>
    (hFU (γ x) (hγU x hx)).differentiableAt
  have hbdry := cgo_boundary_asymptotics hM hF hσ hsσ hbd hFb hhu hr hr0 hr1 hmeas hβ
  exact holomorphicTrace_boundary_claim_chart_of_analytic hab hη hμ hμim hw hht hstar hU hFU hnc
    hγ (fun x hx => hγU x (Ioo_subset_Icc_self hx)) hγinj hb₀
    (fun x hx h0 => (mul_eq_zero.1 h0).resolve_right (hγ' x hx)) hβC hbound hbdry

end PLaplaceGenus

#print axioms PLaplaceGenus.cgo_pullback_eq
#print axioms PLaplaceGenus.cgo_boundary_asymptotics

#print axioms PLaplaceGenus.holomorphicTrace_boundary_claim_chart_of_cgo
