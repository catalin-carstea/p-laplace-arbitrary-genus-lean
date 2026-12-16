import HolomorphicTraceBridgeMeasured

/-!
# Claim (C) of Lemma 9: the current hypothesis `hcur` from face currents

The field `hcur` of `HolomorphicTraceCGOSegment` (the hypothesis `hcur` of
`hmeas_of_trace_current`) compares the pulled-back currents `s_j² (⋆dv_j)(V_j)` of the two
solutions in isothermal complex charts. The equal-currents theorem
(`SameBoundaryCurrents`, proved by `sameBoundaryCurrents_of_weakDN`) gives instead the face
identity `(C₁ ξ₁)₀ = (C₂ ξ₂)₀` in the common real chart `d`, for the chart covectors `ξ_j` of
real solutions. This file is the pointwise algebra connecting the two.

At a face point, let `P_j` be the Jacobian matrix of the change from the chart `d` to an
isothermal complex chart of surface `j` (`P_j N_j P_jᵀ = det P_j · 1`, with
`N_j = normalizedDensity C_j`), `L_j` the real derivative there of the complex chart reading of
the solution, so that the chart covectors of its real and imaginary parts are
`ξ_j^re = P_jᵀ (Re L_j 1, Re L_j i)` and `ξ_j^im = P_jᵀ (Im L_j 1, Im L_j i)` (chain rule), and
`V_j` the image `P_j (-e₁)` of the positive face tangent.

* `isoStar_eq_faceTangentPairing` : `(⋆dv)(V) = (⋆_N ξ^re)(-e₁) + i (⋆_N ξ^im)(-e₁)`.
* `faceTangentPairing_chartHodgeStar_density` : `(⋆_C ξ)(-e₁) = √(det C) (⋆_N ξ)(-e₁)`.
* `hcur_of_face_currents` : with `s_j² = √(det C_j)`, the face identities for the real and
  imaginary parts give `s₁² (⋆dv₁)(V₁) = s₂² (⋆dv₂)(V₂)`.
-/

noncomputable section

namespace PLaplaceGenus

open Complex Matrix

theorem faceTangentPairing_eq_dotProduct (ξ : Covector) :
    faceTangentPairing ξ = ξ ⬝ᵥ ![0, -1] := by
  simp [faceTangentPairing, dotProduct, Fin.sum_univ_two]

/-- **Isothermal star from the face pairing.** -/
theorem isoStar_eq_faceTangentPairing {N P : Mat₂} (hdet : P.det ≠ 0)
    (hP : P * N * Pᵀ = P.det • (1 : Mat₂)) (L : ℂ →L[ℝ] ℂ) {ξre ξim : Covector}
    (hre : ξre = Pᵀ *ᵥ ![(L 1).re, (L I).re]) (him : ξim = Pᵀ *ᵥ ![(L 1).im, (L I).im])
    {V : ℂ} (hV : ![V.re, V.im] = P *ᵥ ![0, -1]) :
    isoStar L V = (faceTangentPairing (chartHodgeStar N ξre) : ℂ) +
      I * (faceTangentPairing (chartHodgeStar N ξim) : ℂ) := by
  have h1 : (isoStar L V).re = faceTangentPairing (chartHodgeStar N ξre) := by
    rw [isoStar_re, faceTangentPairing_eq_dotProduct, hre, chartHodgeStar_transport hdet hP, hV]
  have h2 : (isoStar L V).im = faceTangentPairing (chartHodgeStar N ξim) := by
    rw [isoStar_im, faceTangentPairing_eq_dotProduct, him, chartHodgeStar_transport hdet hP, hV]
  apply Complex.ext <;> simp [h1, h2]

/-- `(⋆_C ξ)(-e₁) = √(det C) (⋆_N ξ)(-e₁)` for `N = normalizedDensity C`, `det C > 0`. -/
theorem faceTangentPairing_chartHodgeStar_density {C : Mat₂} (hC : 0 < C.det) (ξ : Covector) :
    faceTangentPairing (chartHodgeStar C ξ) =
      Real.sqrt C.det * faceTangentPairing (chartHodgeStar (normalizedDensity C) ξ) := by
  have hs : Real.sqrt C.det ≠ 0 := (Real.sqrt_pos.2 hC).ne'
  have hCN : C = Real.sqrt C.det • normalizedDensity C := by
    rw [normalizedDensity, smul_smul, mul_inv_cancel₀ hs, one_smul]
  conv_lhs => rw [hCN]
  rw [chartHodgeStar_smul]
  simp [faceTangentPairing]

/-- **`hcur` from the face currents.** For two surfaces `j = 1, 2` with positive densities
`C_j`, `s_j² = √(det C_j)`, conformal chart Jacobians `P_j` for `N_j = normalizedDensity C_j`,
complex derivatives `L_j` with chart covectors `ξ_j^re`, `ξ_j^im` of the real and imaginary
parts, and isothermal velocities `V_j = P_j(-e₁)`: the face identities
`(C₁ ξ₁)₀ = (C₂ ξ₂)₀` (the conclusion of `SameBoundaryCurrents`) for real and imaginary parts
give `s₁² (⋆dv₁)(V₁) = s₂² (⋆dv₂)(V₂)`. -/
theorem hcur_of_face_currents {C₁ C₂ P₁ P₂ : Mat₂} (hC₁ : 0 < C₁.det) (hC₂ : 0 < C₂.det)
    (hdet₁ : P₁.det ≠ 0) (hdet₂ : P₂.det ≠ 0)
    (hP₁ : P₁ * normalizedDensity C₁ * P₁ᵀ = P₁.det • (1 : Mat₂))
    (hP₂ : P₂ * normalizedDensity C₂ * P₂ᵀ = P₂.det • (1 : Mat₂))
    (L₁ L₂ : ℂ →L[ℝ] ℂ) {ξ₁re ξ₁im ξ₂re ξ₂im : Covector}
    (hre₁ : ξ₁re = P₁ᵀ *ᵥ ![(L₁ 1).re, (L₁ I).re]) (him₁ : ξ₁im = P₁ᵀ *ᵥ ![(L₁ 1).im, (L₁ I).im])
    (hre₂ : ξ₂re = P₂ᵀ *ᵥ ![(L₂ 1).re, (L₂ I).re]) (him₂ : ξ₂im = P₂ᵀ *ᵥ ![(L₂ 1).im, (L₂ I).im])
    {V₁ V₂ : ℂ} (hV₁ : ![V₁.re, V₁.im] = P₁ *ᵥ ![0, -1]) (hV₂ : ![V₂.re, V₂.im] = P₂ *ᵥ ![0, -1])
    {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = Real.sqrt C₁.det) (hs₂ : s₂ ^ 2 = Real.sqrt C₂.det)
    (hfre : (C₁ *ᵥ ξ₁re) 0 = (C₂ *ᵥ ξ₂re) 0) (hfim : (C₁ *ᵥ ξ₁im) 0 = (C₂ *ᵥ ξ₂im) 0) :
    (s₁ : ℂ) ^ 2 * isoStar L₁ V₁ = (s₂ : ℂ) ^ 2 * isoStar L₂ V₂ := by
  rw [isoStar_eq_faceTangentPairing hdet₁ hP₁ L₁ hre₁ him₁ hV₁,
    isoStar_eq_faceTangentPairing hdet₂ hP₂ L₂ hre₂ him₂ hV₂]
  have key : ∀ {C : Mat₂} (hC : 0 < C.det) {s : ℝ} (_ : s ^ 2 = Real.sqrt C.det) (ξ : Covector),
      s ^ 2 * faceTangentPairing (chartHodgeStar (normalizedDensity C) ξ) = -(C *ᵥ ξ) 0 := by
    intro C hC s hs ξ
    rw [hs, ← faceTangentPairing_chartHodgeStar_density hC, faceTangentPairing_chartHodgeStar]
  have e1 := key hC₁ hs₁ ξ₁re
  have e2 := key hC₁ hs₁ ξ₁im
  have e3 := key hC₂ hs₂ ξ₂re
  have e4 := key hC₂ hs₂ ξ₂im
  apply Complex.ext
  · simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
    nlinarith [e1, e2, e3, e4]
  · simp only [mul_add, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
    nlinarith [e1, e2, e3, e4]

end PLaplaceGenus

#print axioms PLaplaceGenus.isoStar_eq_faceTangentPairing
#print axioms PLaplaceGenus.faceTangentPairing_chartHodgeStar_density
#print axioms PLaplaceGenus.hcur_of_face_currents
