import HolomorphicTraceSignBoundary
import HolomorphicTraceBridge

/-!
# Transfer of a holomorphic trace: the measured boundary identity (Lemma 9)

Derivation of the hypothesis `hmeas` of `cgo_boundary_asymptotics`, i.e.
equation (measured) of Lemma 9: on the boundary,
`A_j|∂ = ½ (s_j d_∂(v_j|∂) + i s_j⁻¹ j_{v_j}|∂)` with `A_j = s_j ∂_j v_j`, and the
two restrictions agree when `v₁|∂ = v₂|∂`, `j_{v₁}|∂ = j_{v₂}|∂` and
`s₁ = s₂` on `∂`.

Isothermal complex charts. A chart reading `v : ℂ → ℂ` has real derivative
`L = dv : ℂ →L[ℝ] ℂ`; its `dz`-coefficient is `wirtD L` and the Euclidean
star (`⋆dx = dy`, `⋆dy = -dx`) is `isoStar L V = (⋆L)(V) = -L(iV)`. The
current is `j_v = s² ⋆dv`.

* `wirtD_mul_eq` : `wirtD L · V = ½ (L V + i (⋆L)(V))`, i.e.
  `∂v = ½(dv + i⋆dv)` on a tangent vector `V`.
* `measured_formula` : `s ∂v(V) = ½ (s dv(V) + i s⁻¹ j_v(V))`.
* `measured_eq` : equal traces along the two boundary parametrizations, equal
  pointwise currents and equal `s` give equal pullbacks of `s ∂v`.
* `hmeas_of_trace_current` : the hypothesis `hmeas` of
  `cgo_boundary_asymptotics` in exactly its form.

Link with the equal-currents theorem (`SameBoundaryCurrents`, proved by
`sameBoundaryCurrents_of_weakDN`), which is pointwise on chart faces:

* `faceTangentPairing_current_eq_iff` : in a common chart, the face
  conclusion `(C₁ ξ₁)₀ = (C₂ ξ₂)₀` of `SameBoundaryCurrents` is exactly
  `j_{v₁}(-e₁) = j_{v₂}(-e₁)` for the current `j = ⋆_C dv = s² ⋆_N dv`
  (`chartHodgeStar_smul`: `⋆_{σN} = σ ⋆_N`).
* `chartHodgeStar_transport` : the current transforms as a one-form under a
  positive conformal change of chart `P` (`P N Pᵀ = det P · 1`), so it becomes
  the Euclidean star in the isothermal chart; `isoStar_re`, `isoStar_im`
  identify `isoStar` with the Euclidean `chartHodgeStar 1`.
-/

noncomputable section

namespace PLaplaceGenus

open Set Filter Topology Complex Matrix

/-! ### Pointwise algebra in an isothermal chart -/

/-- The Euclidean Hodge star of a complex-valued real one-form, at `V`:
`(⋆L)(V) = -L(iV)`. -/
def isoStar (L : ℂ →L[ℝ] ℂ) (V : ℂ) : ℂ := -L (I * V)

theorem isoStar_one (L : ℂ →L[ℝ] ℂ) : isoStar L 1 = -L I := by simp [isoStar]

theorem isoStar_I (L : ℂ →L[ℝ] ℂ) : isoStar L I = L 1 := by simp [isoStar, I_mul_I]

theorem clm_apply_eq_re_im (L : ℂ →L[ℝ] ℂ) (V : ℂ) :
    L V = (V.re : ℂ) * L 1 + (V.im : ℂ) * L I := by
  conv_lhs => rw [← Complex.re_add_im V]
  have h1 : (V.re : ℂ) = (V.re : ℝ) • (1 : ℂ) := by simp
  have h2 : (V.im : ℂ) * I = (V.im : ℝ) • I := by simp
  rw [h1, h2, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  simp

/-- `∂v = ½ (dv + i ⋆dv)` on a tangent vector. -/
theorem wirtD_mul_eq (L : ℂ →L[ℝ] ℂ) (V : ℂ) :
    wirtD L * V = (L V + I * isoStar L V) / 2 := by
  unfold wirtD isoStar
  rw [clm_apply_eq_re_im L V, clm_apply_eq_re_im L (I * V)]
  have hre : (I * V).re = -V.im := by simp
  have him : (I * V).im = V.re := by simp
  rw [hre, him]
  conv_lhs => rw [← Complex.re_add_im V]
  push_cast
  linear_combination (-(L I * (V.im : ℂ)) / 2) * I_mul_I

/-- **(measured), pointwise.** `s ∂v(V) = ½ (s dv(V) + i s⁻¹ j_v(V))` with
`j_v = s² ⋆dv`. -/
theorem measured_formula {s : ℝ} (hs : s ≠ 0) (L : ℂ →L[ℝ] ℂ) (V : ℂ) :
    (s : ℂ) * wirtD L * V =
      ((s : ℂ) * L V + I * (s : ℂ)⁻¹ * ((s : ℂ) ^ 2 * isoStar L V)) / 2 := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [mul_assoc, wirtD_mul_eq]
  field_simp

/-- **Equality of the measured restrictions.** Let `γ₁, γ₂` parametrize the
same boundary arc in isothermal charts of surfaces 1 and 2, with velocities
`V₁, V₂` at `x`, and let `v₁, v₂` be the chart readings of the two solutions.
If the traces agree near `x`, the pulled-back currents
`j_{vₖ}(γₖ') = sₖ² (⋆dvₖ)(Vₖ)` agree at `x`, and `s₁ = s₂ ≠ 0` there, then the
pullbacks of `A_k = s_k ∂v_k` agree at `x`. -/
theorem measured_eq {x : ℝ} {γ₁ γ₂ : ℝ → ℂ} {V₁ V₂ : ℂ} {v₁ v₂ : ℂ → ℂ} {s₁ s₂ : ℝ}
    (hγ₁ : HasDerivAt γ₁ V₁ x) (hγ₂ : HasDerivAt γ₂ V₂ x)
    (hv₁ : DifferentiableAt ℝ v₁ (γ₁ x)) (hv₂ : DifferentiableAt ℝ v₂ (γ₂ x))
    (htrace : (fun y => v₁ (γ₁ y)) =ᶠ[𝓝 x] fun y => v₂ (γ₂ y))
    (hcur : (s₁ : ℂ) ^ 2 * isoStar (fderiv ℝ v₁ (γ₁ x)) V₁ =
      (s₂ : ℂ) ^ 2 * isoStar (fderiv ℝ v₂ (γ₂ x)) V₂)
    (hs : s₁ = s₂) (hs0 : s₁ ≠ 0) :
    (s₂ : ℂ) * wirtD (fderiv ℝ v₂ (γ₂ x)) * V₂ = (s₁ : ℂ) * wirtD (fderiv ℝ v₁ (γ₁ x)) * V₁ := by
  have h1 : HasDerivAt (fun y => v₁ (γ₁ y)) (fderiv ℝ v₁ (γ₁ x) V₁) x :=
    hv₁.hasFDerivAt.comp_hasDerivAt x hγ₁
  have h2 : HasDerivAt (fun y => v₂ (γ₂ y)) (fderiv ℝ v₂ (γ₂ x) V₂) x :=
    hv₂.hasFDerivAt.comp_hasDerivAt x hγ₂
  have htan : fderiv ℝ v₁ (γ₁ x) V₁ = fderiv ℝ v₂ (γ₂ x) V₂ :=
    h1.unique (h2.congr_of_eventuallyEq htrace)
  subst hs
  rw [measured_formula hs0, measured_formula hs0, htan, hcur]

/-- **The hypothesis `hmeas` of `cgo_boundary_asymptotics`.** On surface 1 the
exponential solutions are `v₁ = σ e^{εtF}(1 + r)` in an isothermal chart with
boundary curve `γ`, velocity `γ'`, and `s(γ x) = s₁ x`. On surface 2 the
solutions `v₂ ε t` (same trace) are read in an isothermal chart with boundary
curve `γ₂` (same parameter), velocity `γ₂'`, and `A₂ ε t x` is the pullback
of `s₂ ∂v₂`. If the traces agree near each boundary parameter, the pulled-back
currents agree, and `s₁ = s₂ ≠ 0` on the boundary, then `hmeas` holds. -/
theorem hmeas_of_trace_current {a b : ℝ} {γ γ' γ₂ γ₂' : ℝ → ℂ} {F σ s : ℂ → ℂ}
    {r : ℝ → ℝ → ℂ → ℂ} {v₂ : ℝ → ℝ → ℂ → ℂ} {s₁ s₂ : ℝ → ℝ}
    (hγ : ∀ x ∈ Icc a b, HasDerivAt γ (γ' x) x)
    (hγ₂ : ∀ x ∈ Icc a b, HasDerivAt γ₂ (γ₂' x) x)
    (hsγ : ∀ x ∈ Icc a b, s (γ x) = (s₁ x : ℂ))
    (hv₁ : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ
      (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x))
    (hv₂ : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (v₂ ε t) (γ₂ x))
    (htrace : ∀ ε t, ∀ x ∈ Icc a b,
      (fun y => σ (γ y) * cexp (((ε * t : ℝ) : ℂ) * F (γ y)) * (1 + r ε t (γ y))) =ᶠ[𝓝 x]
        fun y => v₂ ε t (γ₂ y))
    (hcur : ∀ ε t, ∀ x ∈ Icc a b,
      (s₁ x : ℂ) ^ 2 * isoStar (fderiv ℝ
        (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) (γ' x) =
      (s₂ x : ℂ) ^ 2 * isoStar (fderiv ℝ (v₂ ε t) (γ₂ x)) (γ₂' x))
    (hs : ∀ x ∈ Icc a b, s₁ x = s₂ x) (hs0 : ∀ x ∈ Icc a b, s₁ x ≠ 0)
    {A₂ : ℝ → ℝ → ℝ → ℂ}
    (hA₂ : ∀ ε t, ∀ x ∈ Icc a b,
      A₂ ε t x = (s₂ x : ℂ) * wirtD (fderiv ℝ (v₂ ε t) (γ₂ x)) * γ₂' x) :
    ∀ ε t, ∀ x ∈ Icc a b, A₂ ε t x = s (γ x) *
      wirtD (fderiv ℝ (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) *
        γ' x := by
  intro ε t x hx
  rw [hA₂ ε t x hx, hsγ x hx]
  exact measured_eq (v₁ := fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z))
    (hγ x hx) (hγ₂ x hx) (hv₁ ε t x hx) (hv₂ ε t x hx) (htrace ε t x hx) (hcur ε t x hx)
    (hs x hx) (hs0 x hx)

/-! ### Link with the pointwise equal-currents theorem -/

theorem chartHodgeStar_smul (σ : ℝ) (N : Mat₂) (ξ : Covector) :
    chartHodgeStar (σ • N) ξ = σ • chartHodgeStar N ξ := by
  simp only [chartHodgeStar, smul_mulVec, mulVec_smul]

/-- The face conclusion `(C₁ ξ₁)₀ = (C₂ ξ₂)₀` of `SameBoundaryCurrents` is the
equality of the currents `j = ⋆_C dv` on the positive face tangent `-e₁`. -/
theorem faceTangentPairing_current_eq_iff (C₁ C₂ : Mat₂) (ξ₁ ξ₂ : Covector) :
    faceTangentPairing (chartHodgeStar C₁ ξ₁) = faceTangentPairing (chartHodgeStar C₂ ξ₂) ↔
      (C₁ *ᵥ ξ₁) 0 = (C₂ *ᵥ ξ₂) 0 := by
  rw [faceTangentPairing_chartHodgeStar, faceTangentPairing_chartHodgeStar, neg_inj]

/-- `Pᵀ R P = det P · R` for the rotation `R` by a right angle. -/
theorem transpose_rotation_mul (P : Mat₂) :
    Pᵀ * conformalRotation * P = P.det • conformalRotation := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [conformalRotation, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two] <;> ring

/-- **Transport of the star under a positive conformal chart change.** If the
chart change has Jacobian `P` with `P N Pᵀ = det P · 1` (it carries `N` to the
Euclidean structure) and `det P ≠ 0`, then for a covector `η` in the new chart
(so `Pᵀ η` in the old one) and a tangent vector `e` in the old chart,
`(⋆_N (Pᵀη))(e) = (⋆_{eucl} η)(P e)`. -/
theorem chartHodgeStar_transport {N P : Mat₂} (hdet : P.det ≠ 0)
    (hP : P * N * Pᵀ = P.det • (1 : Mat₂)) (η e : Covector) :
    chartHodgeStar N (Pᵀ *ᵥ η) ⬝ᵥ e = chartHodgeStar 1 η ⬝ᵥ (P *ᵥ e) := by
  have hinv : IsUnit P.det := isUnit_iff_ne_zero.2 hdet
  -- `R N Pᵀ = Pᵀ R`
  have hkey : conformalRotation * N * Pᵀ = Pᵀ * conformalRotation := by
    have h1 : N * Pᵀ = P.det • P⁻¹ := by
      have := congrArg (fun A => P⁻¹ * A) hP
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one] at this
      exact this
    have h2 : Pᵀ * conformalRotation = P.det • (conformalRotation * P⁻¹) := by
      have := congrArg (fun A => A * P⁻¹) (transpose_rotation_mul P)
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one,
        Matrix.smul_mul] at this
      exact this
    rw [Matrix.mul_assoc, h1, h2, Matrix.mul_smul]
  have hv : conformalRotation *ᵥ (N *ᵥ (Pᵀ *ᵥ η)) = Pᵀ *ᵥ (conformalRotation *ᵥ η) := by
    rw [mulVec_mulVec, mulVec_mulVec, hkey, ← mulVec_mulVec]
  simp only [chartHodgeStar, Matrix.one_mulVec]
  rw [hv, mulVec_transpose, dotProduct_mulVec]

/-- The real part of `isoStar` is the Euclidean `chartHodgeStar 1` of the real
covector `(Re L 1, Re L i)` on `(Re V, Im V)`. -/
theorem isoStar_re (L : ℂ →L[ℝ] ℂ) (V : ℂ) :
    (isoStar L V).re = chartHodgeStar 1 ![(L 1).re, (L I).re] ⬝ᵥ ![V.re, V.im] := by
  rw [dotProduct_two, chartHodgeStar_zero, chartHodgeStar_one, isoStar,
    clm_apply_eq_re_im L (I * V)]
  simp [Complex.mul_re]
  ring

/-- The imaginary part of `isoStar`, likewise. -/
theorem isoStar_im (L : ℂ →L[ℝ] ℂ) (V : ℂ) :
    (isoStar L V).im = chartHodgeStar 1 ![(L 1).im, (L I).im] ⬝ᵥ ![V.re, V.im] := by
  rw [dotProduct_two, chartHodgeStar_zero, chartHodgeStar_one, isoStar,
    clm_apply_eq_re_im L (I * V)]
  simp [Complex.mul_im]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.wirtD_mul_eq
#print axioms PLaplaceGenus.measured_formula
#print axioms PLaplaceGenus.measured_eq
#print axioms PLaplaceGenus.hmeas_of_trace_current
#print axioms PLaplaceGenus.faceTangentPairing_current_eq_iff
#print axioms PLaplaceGenus.chartHodgeStar_transport
#print axioms PLaplaceGenus.isoStar_re
#print axioms PLaplaceGenus.isoStar_im
